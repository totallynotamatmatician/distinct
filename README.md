# Liouville–Goldbach with distinct summands

`Distinct.lean` proves, in Lean 4:

```lean
theorem distinct_odd_omega (N : ℕ) (hEven : Even N) (hN : 6 < N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = N ∧
      Odd (ArithmeticFunction.cardFactors a) ∧ Odd (ArithmeticFunction.cardFactors b)
```

Every even N > 6 is a sum of two different positive integers, each with an odd number of
prime factors counted with multiplicity. N = 4 and N = 6 are exceptions
(`not_distinctNegativePair_four`, `not_distinctNegativePair_six`).

## Dependency

The file builds on the formalised proof of the Liouville–Goldbach theorem at
https://github.com/CaptainSude/Liouville-Goldbach (commit `da3c528c16975781e21f3b7270c61331e70da8d2`).
That repository is not copied here; fetch it yourself.

## Build

```text
git clone https://github.com/CaptainSude/Liouville-Goldbach
cd Liouville-Goldbach && git checkout da3c528c16975781e21f3b7270c61331e70da8d2
cd lean
mkdir Goldbach && cp /path/to/Distinct.lean Goldbach/
printf '\n[[lean_lib]]\nname = "Goldbach"\n' >> lakefile.toml
lake exe cache get
lake build Goldbach.Distinct
```

This uses the repository's own pinned versions (Lean v4.34.0-rc2, mathlib `de2ef682`).
No change to the published sources is needed.

## Checks made (27 November 2026)

- Builds with no errors and no `sorry`.
- `#print axioms Goldbach.distinct_odd_omega` gives `propext`, `Classical.choice`, `Quot.sound`.
- `lake env leanchecker Goldbach LiouvilleGoldbach` exits 0 (Lean's kernel replayed standalone).
  A second, independently written kernel was not run.

## Idea of the proof

The rigidity part of the published proof applies to any sign function f with
f(2n) = −f(n), f(3n) = −f(n) and no a + b = 2p with f(a) = f(b) = +1.
Take f = −λ, except f(p) = −1 (`mirror`). If 2p had no decomposition into two different
summands with λ = −1, this f would satisfy those hypotheses (`mirror_intervalSigns`).
Its odd completion mod p is minus that of λ (`oddCompletion_mirror`), so the published
contradiction applies. General even N follows by scaling, with seven small cases by hand.

## Provenance

Found and formalised with the help of an AI assistant (Claude). Whether the statement is
already known is not established.
