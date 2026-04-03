/-
Copyright (c) 2026 Oliver Butterley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Butterley
-/
import Examples.CKA.Defs
import VCVio.CryptoFoundations.KeyEncapMech

/-!
# CKA from KEMs (Section 4.1.2)

Construction of a CKA scheme from any key-encapsulation mechanism, following
Section 4.1.2 of Alwen–Coretti–Dodis (ePrint 2018/1037).

## Construction

Given a KEM with key generation `Gen`, encapsulation `Enc`, and
decapsulation `Dec`:

- **Init key**: a KEM keypair `(pk, sk) ←$ Gen`.
- **CKA-Init-A(pk, sk)**: sender state `γ^A := inl pk`.
- **CKA-Init-B(pk, sk)**: receiver state `γ^B := inr sk`.
- **CKA-S(inl pk)**: encapsulate `(c, I) ←$ Enc(pk)`, generate fresh
  `(pk', sk') ←$ Gen`, set `T := (c, pk')`, new state `γ' := inr sk'`.
  Return `(γ', T, I)`.
- **CKA-R(inr sk, T)**: parse `T = (c, pk')`, decapsulate
  `I ← Dec(sk, c)`, new state `γ' := inl pk'`. Return `(γ', I)`.

The state type is `PK ⊕ SK`. After the role swap in `CKA_Game`, the
sender always holds `inl pk` and the receiver always holds `inr sk`.

## Main Results

- `kemCKA` — the CKA scheme built from a KEM.

## Correspondence with the paper

| Paper                        | Lean                        | Status |
|------------------------------|-----------------------------|--------|
| CKA from KEM (Sec 4.1.2)   | `kemCKA`                     | ✓      |
| Theorem 2 (KEM → CKA)      | `kemCKA_secure`              | sorry  |
| Reduction (Thm 2 proof)     | `kemCKA_IND_CPA_reduction`   | stub   |
-/

open OracleSpec OracleComp ENNReal

universe u v

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}

section kemCKA

variable [Inhabited PK] [Inhabited SK] [Inhabited K] [Inhabited C]

/-- CKA scheme built from a KEM (Section 4.1.2).

The state type is `PK ⊕ SK`: the sender holds `Sum.inl pk` and the
receiver holds `Sum.inr sk`. The `CKA_Game` role swap maintains this
invariant across rounds.

The CKA message type is `C × PK`: the KEM ciphertext paired with the
sender's fresh public key. The CKA key type is the KEM shared key `K`.

The `send` and `receive` branches for the wrong sum constructor are
unreachable under the game invariant and return `default` values.

Note: `CKA-R` uses `Option.getD` on the KEM decapsulation result.
For a perfectly correct KEM, `Dec(sk, c)` always returns `some k`
on honestly generated ciphertexts, so this is harmless in that
setting. Theorem 2 assumes KEM IND-CPA security, which (combined
with perfect correctness) ensures the keys agree. -/
def kemCKA (kem : KEMScheme (OracleComp spec) K PK SK C) :
    CKAScheme (OracleComp spec) (PK × SK) (PK ⊕ SK) (C × PK) K where
  initA := fun ⟨pk, _⟩ => return Sum.inl pk
  initB := fun ⟨_, sk⟩ => return Sum.inr sk
  send := fun
    | .inl pk => do
      let (c, kI) ← kem.encaps pk
      let (pk', sk') ← kem.keygen
      return (.inr sk', (c, pk'), kI)
    | .inr _ =>
      -- Unreachable: sender always holds `inl pk`.
      return (.inr default, default, default)
  receive := fun
    | .inr sk, (c, pk') => do
      let kOpt ← kem.decaps sk c
      return (.inl pk', kOpt.getD default)
    | .inl _, _ =>
      -- Unreachable: receiver always holds `inr sk`.
      return (.inl default, default)

end kemCKA

/-! ## Theorem 2: KEM IND-CPA Security → CKA Security

The reduction builds a KEM IND-CPA adversary `B` from a CKA adversary
`A` as follows. Given a KEM challenge `(pk, c, k)` where `k` is either
the real encapsulated key or a random key:

- In the CKA init phase, `B` uses `pk` as the initial sender state
  (embedded in `CKA-Init-A`).
- When `A` makes its first send query, `B` uses the challenge ciphertext
  `c` and key `k` in place of a fresh encapsulation, and generates a
  fresh keypair `(pk', sk')` for subsequent rounds.
- For all other rounds, `B` simulates honestly using fresh KEM operations.
- `B` outputs whatever `A` outputs.

Since our simplified CKA game challenges every epoch (not just one), the
reduction applies to the first epoch. A hybrid argument over epochs would
give a tighter bound for multi-epoch challenges, but the single-epoch
statement suffices for Theorem 2.
-/

section Theorem2

variable [Inhabited PK] [Inhabited SK] [Inhabited K] [Inhabited C]
  [SampleableType K] [SampleableType (PK × SK)]

/-- The KEM IND-CPA adversary constructed from a CKA adversary against
`kemCKA kem` (Theorem 2). Given the KEM challenge `(pk, c*, k*)`, the
reduction embeds `pk` as the CKA sender state and `(c*, k*)` as the
first epoch's ciphertext and key. -/
def kemCKA_IND_CPA_reduction
    {kem : KEMScheme (OracleComp spec) K PK SK C}
    (adversary : (kemCKA kem).CKA_Adversary)
    (runtime : ProbCompRuntime (OracleComp spec)) :
    kem.IND_CPA_Adversary where
  State := Unit
  preChallenge := fun _ => return ()
  postChallenge := fun () _ _ => return true
  -- TODO: implement the actual reduction

/-- **Theorem 2** (Alwen–Coretti–Dodis, Section 4.1.2).

If KEM is `(t', ε)`-IND-CPA-secure, then `kemCKA kem` is
`(t, 0, ε)`-CKA-secure for `t ≈ t'`. Formally, for every CKA adversary
`A` there exists a KEM IND-CPA adversary `B` such that
`Adv^CKA(A) ≤ Adv^KEM_cpa(B)`. -/
theorem kemCKA_secure
    {kem : KEMScheme (OracleComp spec) K PK SK C}
    (runtime : ProbCompRuntime (OracleComp spec))
    (adversary : (kemCKA kem).CKA_Adversary) :
    (kemCKA kem).CKA_Advantage runtime adversary ≤
      kem.IND_CPA_Advantage runtime
        (kemCKA_IND_CPA_reduction adversary runtime) := by
  sorry

end Theorem2
