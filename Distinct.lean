import LiouvilleGoldbach.Main
import Mathlib.Tactic.NormNum.Prime

/-!
# Liouville–Goldbach with two *different* summands

The published theorem (`LiouvilleGoldbach.liouville_goldbach`) says that every even `N > 2` is a
sum `a + b` with `λ(a) = λ(b) = -1`. For half of all `N` this is witnessed by the trivial
decomposition `N/2 + N/2`. Here we show that the summands can always be taken different:

  `distinct_liouville_goldbach : Even N → 6 < N → ∃ a ≠ b, a + b = N ∧ λ a = -1 ∧ λ b = -1`

and that `N = 4` and `N = 6` are genuine exceptions.

## How it is proved

Everything rests on the published development (`LiouvilleGoldbach/*.lean`, compiled here with a
three-line compatibility change, see `NOTES.md`). Its key lemmas are stated for an *abstract*
sign function `f` satisfying `IntervalSigns p f`:

* `f n = ±1` on `(0, 2p)`, `f (2n) = -f n`, `f (3n) = -f n`, and
* there is no `a + b = 2p` with `f a = f b = 1`.

The published proof applies them to `f = λ`. We apply them to the *mirrored* function
`mirror p n = -λ n` (and `-1` at `n = p`). If `2p` had no pair of different summands with
`λ = -1`, then `mirror p` would satisfy `IntervalSigns p`, the published commuting-square lemmas
would give exact doubling and tripling for its odd completion, hence (the odd completion of
`mirror p` being minus that of `λ`) for the odd completion of `λ`, and the rest of the published
argument produces the same contradiction. The passage from `2p` to all even `N > 6` follows the
published reduction, with one more prime divisor peeled off.
-/

namespace Goldbach

open LiouvilleGoldbach LiouvilleGoldbach.Final

/-- `N` is a sum of two different positive integers of Liouville value `-1`. -/
def DistinctNegativePair (N : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = N ∧ liouville a = -1 ∧ liouville b = -1

/-- The mirrored sign function: minus the Liouville function, except that the value at `p`
itself is kept equal to `-1`. -/
def mirror (p n : ℕ) : ℤ := if n = p then -1 else -liouville n

theorem mirror_of_ne {p n : ℕ} (h : n ≠ p) : mirror p n = -liouville n := by
  simp [mirror, h]

/-- If `2p` has no pair of different summands with `λ = -1`, the mirrored function satisfies the
hypotheses of the published interval lemmas. -/
theorem mirror_intervalSigns {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h : ¬ DistinctNegativePair (2 * p)) : IntervalSigns p (mirror p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn _
    by_cases hnp : n = p
    · right
      simp [mirror, hnp]
    · rw [mirror_of_ne hnp]
      rcases liouville_sign hn with h1 | h1
      · right; rw [h1]
      · left; rw [h1]; norm_num
  · intro n hn hnp
    have h2 : 2 * n ≠ p := by
      intro he
      have := hp.eq_one_or_self_of_dvd 2 ⟨n, he.symm⟩
      omega
    have h1 : n ≠ p := by omega
    rw [mirror_of_ne h2, mirror_of_ne h1, ArithmeticFunction.liouville_apply_mul,
      liouville_prime Nat.prime_two]
    ring
  · intro n hn h3n
    have h3 : 3 * n ≠ p := by
      intro he
      have := hp.eq_one_or_self_of_dvd 3 ⟨n, he.symm⟩
      omega
    have h1 : n ≠ p := by omega
    rw [mirror_of_ne h3, mirror_of_ne h1, ArithmeticFunction.liouville_apply_mul,
      liouville_prime Nat.prime_three]
    ring
  · intro a b ha hb hab hs
    by_cases hap : a = p
    · have hm : mirror p a = -1 := by simp [mirror, hap]
      have := hs.1
      omega
    · have hbp : b ≠ p := by omega
      have hne : a ≠ b := by omega
      have h1 := hs.1
      have h2 := hs.2
      rw [mirror_of_ne hap] at h1
      rw [mirror_of_ne hbp] at h2
      exact h ⟨a, b, ha, hb, hne, hab, by omega, by omega⟩

/-- The odd completion of the mirrored function is minus the odd completion of `λ`. -/
theorem oddCompletion_mirror {p : ℕ} [NeZero p] (hp3 : 3 < p) (x : ZMod p) :
    oddCompletion p (mirror p) x = -oddCompletion p liouville x := by
  have hle := ZMod.natAbs_valMinAbs_le x
  have hne : x.valMinAbs.natAbs ≠ p := by omega
  simp only [oddCompletion, mirror_of_ne hne]
  ring

/-- **Prime case.** For every prime `p > 3`, the number `2p` is a sum of two different positive
integers of Liouville value `-1` (so not just `p + p`). -/
theorem negative_distinct_prime_pairs {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    DistinctNegativePair (2 * p) := by
  by_contra hpair
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpmod3 : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have he := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd
    omega
  have H := mirror_intervalSigns hp hp3 hpair
  let F := oddCompletion p liouville
  have hF0 : F 0 = 0 := oddCompletion_zero p liouville
  have hF1 : F 1 = 1 := by
    exact oddCompletion_one (by omega) ArithmeticFunction.liouville_apply_one
  have hFneg : ∀ x, F (-x) = -F x := oddCompletion_neg hpodd
  have hFtwo : ∀ x, F (2 * x) = -F x := by
    intro x
    have hx := H.commuting_completion_two hp3 hpodd hpmod3 x
    rw [oddCompletion_mirror hp3, oddCompletion_mirror hp3] at hx
    change oddCompletion p liouville (2 * x) = -oddCompletion p liouville x
    linarith
  have hFthree : ∀ x, F (3 * x) = -F x := by
    intro x
    have hx := H.commuting_completion_three hp3 hpodd hpmod3 x
    rw [oddCompletion_mirror hp3, oddCompletion_mirror hp3] at hx
    change oddCompletion p liouville (3 * x) = -oddCompletion p liouville x
    linarith
  have hm1 : F (-1) = -1 := by simpa [hF1] using hFneg 1
  have h2 : F 2 = -1 := by simpa [hF1] using hFtwo 1
  have h3 : F 3 = -1 := by simpa [hF1] using hFthree 1
  have hsign : ∀ x : ZMod p, x ≠ 0 → F x = 1 ∨ F x = -1 := by
    intro x hx
    have hs := oddCompletion_sign H hpodd hx
    rw [oddCompletion_mirror hp3] at hs
    change oddCompletion p liouville x = 1 ∨ oddCompletion p liouville x = -1
    rcases hs with hs | hs
    · right; linarith
    · left; linarith
  have hFnz : ∀ x : ZMod p, x ≠ 0 → F x ≠ 0 := by
    intro x hx
    rcases hsign x hx with hs | hs <;> omega
  have hminus : IsGood F (-1) := by
    intro x
    simpa [hm1] using hFneg x
  have htwo : IsGood F 2 := by
    intro x
    simpa [h2] using hFtwo x
  have hthree : IsGood F 3 := by
    intro x
    simpa [h3] using hFthree x
  have hlocal : ∀ a b : ℕ, 0 < a → 0 < b → 2 * (a * b) < p →
      F ((a * b : ℕ) : ZMod p) = F a * F b := by
    intro a b ha hb hab
    simpa only [Nat.cast_mul] using
      oddCompletion_short_mul ArithmeticFunction.liouville_apply_mul ha hb hab
  have hmul := half_interval_extension_via_invariance p hp hp3 F hF0 hF1 hFnz
    hminus htwo hthree hlocal
  exact no_multiplicative_agreement_of_odd hp hp3 F (fun x y _ _ => hmul x y)
    hsign hm1 (fun n hn hnp => oddCompletion_nat hn hnp)

/-! ## From twice a prime to all even numbers -/

theorem DistinctNegativePair.scale {N c : ℕ} (h : DistinctNegativePair N)
    (hc : 0 < c) (hlam : liouville c = 1) : DistinctNegativePair (c * N) := by
  rcases h with ⟨a, b, ha, hb, hne, hab, hlama, hlamb⟩
  refine ⟨c * a, c * b, Nat.mul_pos hc ha, Nat.mul_pos hc hb, ?_, ?_, ?_, ?_⟩
  · intro he
    exact hne (Nat.eq_of_mul_eq_mul_left hc he)
  · rw [← mul_add, hab]
  · rw [ArithmeticFunction.liouville_apply_mul, hlam, hlama, one_mul]
  · rw [ArithmeticFunction.liouville_apply_mul, hlam, hlamb, one_mul]

/-- If a prime `p > 3` divides `m`, then `2m` has a distinct negative pair: scale the published
`(+,+)` pair at `2p` when the cofactor has `λ = -1`, and the mirrored pair when it has `λ = 1`. -/
theorem distinctNegativePair_of_large_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hp3 : 3 < p) (hpdvd : p ∣ m) : DistinctNegativePair (2 * m) := by
  rcases hpdvd with ⟨c, rfl⟩
  have hc : 0 < c := Nat.pos_of_mul_pos_left hm
  rcases liouville_sign hc with hlamc | hlamc
  · have h := (negative_distinct_prime_pairs hp hp3).scale hc hlamc
    convert h using 1
    ring
  · rcases positive_prime_pairs p hp hp3 with ⟨a, b, ha, hb, hab, hlama, hlamb⟩
    have hne : a ≠ b := by
      intro he
      have hap : a = p := by omega
      rw [hap, liouville_prime hp] at hlama
      norm_num at hlama
    refine ⟨c * a, c * b, Nat.mul_pos hc ha, Nat.mul_pos hc hb, ?_, ?_, ?_, ?_⟩
    · intro he
      exact hne (Nat.eq_of_mul_eq_mul_left hc he)
    · calc
        c * a + c * b = c * (a + b) := by ring
        _ = c * (2 * p) := by rw [hab]
        _ = 2 * (p * c) := by ring
    · rw [ArithmeticFunction.liouville_apply_mul, hlamc, hlama, mul_one]
    · rw [ArithmeticFunction.liouville_apply_mul, hlamc, hlamb, mul_one]

private theorem base {N a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) (hab : a + b = N) :
    DistinctNegativePair N :=
  ⟨a, b, ha.pos, hb.pos, hne, hab, liouville_prime ha, liouville_prime hb⟩

theorem distinctNegativePair_8 : DistinctNegativePair 8 :=
  base (a := 3) (b := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem distinctNegativePair_12 : DistinctNegativePair 12 :=
  base (a := 5) (b := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem distinctNegativePair_18 : DistinctNegativePair 18 :=
  base (a := 7) (b := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem distinctNegativePair_16 : DistinctNegativePair 16 :=
  base (a := 3) (b := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem distinctNegativePair_24 : DistinctNegativePair 24 :=
  base (a := 5) (b := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem distinctNegativePair_36 : DistinctNegativePair 36 :=
  base (a := 5) (b := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem distinctNegativePair_54 : DistinctNegativePair 54 :=
  base (a := 7) (b := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every `m > 3` gives a distinct negative pair at `2m`. Peel off up to three prime divisors:
as soon as one of them exceeds `3` we are done by the prime case, otherwise `2m` is a multiple,
by a factor of Liouville value `1`, of one of `8, 12, 18, 16, 24, 36, 54`. -/
theorem distinctNegativePair_two_mul {m : ℕ} (hm : 3 < m) : DistinctNegativePair (2 * m) := by
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  by_cases hpbig : 3 < p
  · exact distinctNegativePair_of_large_prime (by omega) hp hpbig hpdiv
  have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
  rcases hpdiv with ⟨c, hmc⟩
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.mul_zero] at hmc; omega
    · exact h0
  have hc1 : c ≠ 1 := by
    intro h1
    rw [h1, Nat.mul_one] at hmc
    omega
  obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd hc1
  have hcm : c ∣ m := by rw [hmc]; exact dvd_mul_left c p
  by_cases hqbig : 3 < q
  · exact distinctNegativePair_of_large_prime (by omega) hq hqbig (dvd_trans hqdiv hcm)
  have hq23 : q = 2 ∨ q = 3 := by have := hq.two_le; omega
  rcases hqdiv with ⟨d, hcd⟩
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.mul_zero] at hcd; omega
    · exact h0
  rcases liouville_sign hd with hlamd | hlamd
  · -- `m = p * q * d` with `λ d = 1`
    have hbase : DistinctNegativePair (2 * (p * q)) := by
      rcases hp23 with rfl | rfl <;> rcases hq23 with rfl | rfl
      · exact distinctNegativePair_8
      · exact distinctNegativePair_12
      · exact distinctNegativePair_12
      · exact distinctNegativePair_18
    convert hbase.scale hd hlamd using 1
    rw [hmc, hcd]
    ring
  · -- `λ d = -1`, so `d ≠ 1` and there is a third prime
    have hd1 : d ≠ 1 := by
      intro h1
      rw [h1, ArithmeticFunction.liouville_apply_one] at hlamd
      norm_num at hlamd
    obtain ⟨r, hr, hrdiv⟩ := Nat.exists_prime_and_dvd hd1
    have hdc : d ∣ c := by rw [hcd]; exact dvd_mul_left d q
    by_cases hrbig : 3 < r
    · exact distinctNegativePair_of_large_prime (by omega) hr hrbig
        (dvd_trans hrdiv (dvd_trans hdc hcm))
    have hr23 : r = 2 ∨ r = 3 := by have := hr.two_le; omega
    rcases hrdiv with ⟨e, hde⟩
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0, Nat.mul_zero] at hde; omega
      · exact h0
    have hlame : liouville e = 1 := by
      rw [hde, ArithmeticFunction.liouville_apply_mul, liouville_prime hr] at hlamd
      linarith
    have hbase : DistinctNegativePair (2 * (p * q * r)) := by
      rcases hp23 with rfl | rfl <;> rcases hq23 with rfl | rfl <;> rcases hr23 with rfl | rfl
      · exact distinctNegativePair_16
      · exact distinctNegativePair_24
      · exact distinctNegativePair_24
      · exact distinctNegativePair_36
      · exact distinctNegativePair_24
      · exact distinctNegativePair_36
      · exact distinctNegativePair_36
      · exact distinctNegativePair_54
    convert hbase.scale he hlame using 1
    rw [hmc, hcd, hde]
    ring

/-- **Liouville–Goldbach with different summands.** Every even `N > 6` is a sum of two different
positive integers, each with Liouville value `-1`. -/
theorem distinct_liouville_goldbach (N : ℕ) (hEven : Even N) (hN : 6 < N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = N ∧
      ArithmeticFunction.liouville a = -1 ∧ ArithmeticFunction.liouville b = -1 := by
  rcases hEven with ⟨m, rfl⟩
  rcases distinctNegativePair_two_mul (m := m) (by omega) with ⟨a, b, ha, hb, hne, hab, h1, h2⟩
  exact ⟨a, b, ha, hb, hne, by omega, h1, h2⟩

/-- Liouville value `-1` means an odd number of prime factors, counted with multiplicity. -/
theorem odd_cardFactors_of_liouville {a : ℕ} (ha : 0 < a)
    (h : ArithmeticFunction.liouville a = -1) : Odd (ArithmeticFunction.cardFactors a) := by
  rw [ArithmeticFunction.liouville_apply (Nat.ne_of_gt ha)] at h
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  rw [hodd.neg_one_pow] at h
  norm_num at h

/-- The same theorem without the Liouville function: every even `N > 6` is a sum of two
different positive integers, each with an odd number of prime factors (with multiplicity). -/
theorem distinct_odd_omega (N : ℕ) (hEven : Even N) (hN : 6 < N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = N ∧
      Odd (ArithmeticFunction.cardFactors a) ∧ Odd (ArithmeticFunction.cardFactors b) := by
  obtain ⟨a, b, ha, hb, hne, hab, h1, h2⟩ := distinct_liouville_goldbach N hEven hN
  exact ⟨a, b, ha, hb, hne, hab, odd_cardFactors_of_liouville ha h1,
    odd_cardFactors_of_liouville hb h2⟩

/-! ## The bound `6` is sharp -/

private theorem liouville_four : liouville 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, ArithmeticFunction.liouville_apply_mul,
    liouville_prime Nat.prime_two]
  norm_num

theorem not_distinctNegativePair_four : ¬ DistinctNegativePair 4 := by
  rintro ⟨a, b, ha, hb, hne, hab, h1, h2⟩
  have ha4 : a < 4 := by omega
  interval_cases a
  · rw [ArithmeticFunction.liouville_apply_one] at h1; norm_num at h1
  · omega
  · have hb1 : b = 1 := by omega
    rw [hb1, ArithmeticFunction.liouville_apply_one] at h2; norm_num at h2

theorem not_distinctNegativePair_six : ¬ DistinctNegativePair 6 := by
  rintro ⟨a, b, ha, hb, hne, hab, h1, h2⟩
  have ha6 : a < 6 := by omega
  interval_cases a
  · rw [ArithmeticFunction.liouville_apply_one] at h1; norm_num at h1
  · have hb4 : b = 4 := by omega
    rw [hb4, liouville_four] at h2; norm_num at h2
  · omega
  · rw [liouville_four] at h1; norm_num at h1
  · have hb1 : b = 1 := by omega
    rw [hb1, ArithmeticFunction.liouville_apply_one] at h2; norm_num at h2

end Goldbach
