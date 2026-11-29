import Mathlib

/-!
Fixed-cofactor finiteness for independent prime-shift chains in Erdős #1052.

The final two theorems allow the fixed odd numerator coefficient that arises
when telescoping a finite family of chain balances. They extend note #332159.

The least prime divisor of the multiplier is uniformly bounded in three regimes.
Write B = 2^b + 1, and let k be the number of chains. For a sufficiently rough
multiplier, exactly Ω(B/D) endpoints are at most B. The surviving large endpoints
number at least Ω(oddPart(b)) + 1 by repeated odd-power factorization. When only
one endpoint can escape, bounded endpoints are absorbed into the one-chain
finiteness argument from the earlier notes. An additional Sophie Germain
factorization excludes twice an odd prime when only two endpoints survive.

The exact-cofactor split for two marked primes is in PR #74287. The three-factor
argument there follows the merged parent reduction by @strantalis. The one-chain
material below is the earlier proof from note #199095. The use of odd composite
multipliers complements @kaleidoKurt's pairwise-coprime extraction in note #287782.

The theorem concerns the indicated chain model. Applying it to arbitrary unitary
perfect numbers would require extracting the fixed-start pure chains and the
exact balance used in the statement.
-/


/-! Rational accumulation is impossible along an infinite single prime-shift branch. -/

open Filter
open scoped Topology

namespace OMA.PrimeShiftLimit

lemma shift_ge_two {j : ℕ} (hj : 0 < j) : 2 ≤ 2 ^ j := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j by omega)

lemma jump_unique {d r s t j k : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hsd : s ≤ d) (htd : t ≤ d)
    (h1 : s + d = 2 ^ j * r) (h2 : t + d = 2 ^ k * r) : j = k := by
  have no_lt (j k s t : ℕ) (hb : 0 < s) (hc : t ≤ d)
      (h1 : s + d = 2 ^ j * r) (h2 : t + d = 2 ^ k * r) : ¬ j < k := by
    intro h
    have hpow : 2 ^ (j + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Nat.mul_le_mul_right r hpow
    rw [pow_succ, mul_assoc, mul_comm 2 r, ← mul_assoc, ← h1, ← h2] at hh
    omega
  exact le_antisymm (le_of_not_gt (no_lt k j t s ht hsd h2 h1))
    (le_of_not_gt (no_lt j k s t hs htd h1 h2))

theorem no_bounded_remainders (p j r : ℕ → ℕ) (d : ℕ)
    (hprime : ∀ n, (p n).Prime) (hlarge : ∀ n, 2 < p n)
    (hj : ∀ n, 0 < j n) (hshift : ∀ n, p (n + 1) + 1 = 2 ^ j n * p n)
    (hr : ∀ n, 0 < r n ∧ r n ≤ d)
    (hrshift : ∀ n, r (n + 1) + d = 2 ^ j n * r n) : False := by
  have same_jump {u v : ℕ} (h : r u = r v) : j u = j v := by
    apply jump_unique (hr (u + 1)).1 (hr (v + 1)).1
      (hr (u + 1)).2 (hr (v + 1)).2 (hrshift u)
    simpa only [h] using hrshift v
  have same_next {u v : ℕ} (h : r u = r v) : r (u + 1) = r (v + 1) := by
    have hu := hrshift u
    rw [h, same_jump h, ← hrshift v] at hu
    omega
  obtain ⟨i, k, hik, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := r) (t := Set.Icc (1 : ℕ) d) (fun n => ⟨(hr n).1, (hr n).2⟩) (Set.finite_Icc 1 d)
  let t := k - i
  have ht : 0 < t := by dsimp [t]; omega
  have hper (a : ℕ) : r (i + a) = r (i + a + t) := by
    induction a with
    | zero =>
      simpa only [Nat.add_zero, show i + t = k by dsimp [t]; omega] using heq
    | succ a ih =>
      simpa only [Nat.add_succ, Nat.add_right_comm (i + a) t 1] using same_next ih
  have hmul (a b : ℕ) : r (i + a) = r (i + a + t * b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      exact ih.trans (by simpa [Nat.mul_succ, Nat.add_assoc] using hper (a + t * b))
  let : Fact (p i).Prime := ⟨hprime i⟩
  let z (n : ℕ) : ZMod (p i) := p n
  have htwo : (2 : ZMod (p i)) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 (p i)).mp h
    exact (not_le_of_gt (hlarge i)) (Nat.le_of_dvd (by decide) hd)
  have htrans (n : ℕ) : z (n + 1) + 1 = 2 ^ j n * z n := by
    simpa only [z, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      using congrArg (fun m : ℕ => (m : ZMod (p i))) (hshift n)
  have back (a b : ℕ) (h : z (i + a) = z (i + a + t * b)) :
      z i = z (i + t * b) := by
    induction a with
    | zero => simpa using h
    | succ a ih =>
      apply ih
      have hjump := same_jump (hmul a b)
      apply mul_left_cancel₀ (pow_ne_zero (j (i + a)) htwo)
      rw [← htrans (i + a), hjump, ← htrans (i + a + t * b)]
      congr 1
      simpa only [Nat.add_succ, Nat.add_right_comm (i + a) (t * b) 1] using h
  obtain ⟨u, v, huv, hz⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => z (i + t * n)) (fun _ => Set.mem_univ _) (Set.toFinite Set.univ)
  have hpos : 0 < t * (v - u) := Nat.mul_pos ht (by omega)
  have he : z i = z (i + t * (v - u)) := by
    apply back (t * u) (v - u)
    simpa only [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le huv.le] using hz
  have hdvd : p i ∣ p (i + t * (v - u)) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [show (p (i + t * (v - u)) : ZMod (p i)) = z (i + t * (v - u)) from rfl, ← he]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have hstrict : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    have hh := Nat.mul_le_mul_right (p n) (shift_ge_two (hj n))
    rw [← hshift n] at hh
    have := hlarge n
    omega
  have hne := (hstrict (show i < i + t * (v - u) by omega)).ne
  exact hne ((Nat.prime_dvd_prime_iff_eq (hprime i) (hprime _)).mp hdvd)

open Finset

abbrev shiftSum (j : ℕ → ℕ) (n : ℕ) : ℕ := ∑ t ∈ range n, j t

noncomputable abbrev normalized (p j : ℕ → ℕ) (n : ℕ) : ℝ :=
  (p n : ℝ) / (2 : ℝ) ^ shiftSum j n

theorem no_rational_normalized_limit (p j : ℕ → ℕ) (m d : ℕ) (hd : 0 < d)
    (hprime : ∀ n, (p n).Prime) (hlarge : ∀ n, 2 < p n)
    (hj : ∀ n, 0 < j n) (hshift : ∀ n, p (n + 1) + 1 = 2 ^ j n * p n)
    (hlim : Tendsto (normalized p j) atTop (𝓝 ((m : ℝ) / d))) : False := by
  let A (n : ℕ) : ℝ := (2 : ℝ) ^ shiftSum j n
  let lower (n : ℕ) : ℝ := ((p n : ℝ) - 1) / A n
  have hA (n : ℕ) : 0 < A n := by dsimp [A]; positivity
  have hA_next (n : ℕ) : A (n + 1) = A n * (2 : ℝ) ^ j n := by
    simp only [A, shiftSum, Finset.sum_range_succ, pow_add]
  have hpow (n : ℕ) : (2 : ℝ) ≤ (2 : ℝ) ^ j n := by
    exact_mod_cast shift_ge_two (hj n)
  have hcast_shift (n : ℕ) : (p (n + 1) : ℝ) + 1 = (2 : ℝ) ^ j n * (p n : ℝ) := by
    exact_mod_cast hshift n
  have hstep (n : ℕ) : normalized p j (n + 1) = normalized p j n - 1 / A (n + 1) := by
    change _ / A (n + 1) = _ / A n - 1 / A (n + 1)
    rw [hA_next]
    have hp : (2 : ℝ) ^ j n ≠ 0 := by positivity
    field_simp [(hA n).ne', hp]
    nlinarith [hcast_shift n]
  have hstrict : StrictAnti (normalized p j) := strictAnti_nat_of_succ_lt fun n => by
    rw [hstep]
    exact sub_lt_self _ (one_div_pos.mpr (hA _))
  have hlower_mono : Monotone lower := monotone_nat_of_le_succ fun n => by
    change ((p n : ℝ) - 1) / A n ≤ ((p (n + 1) : ℝ) - 1) / A (n + 1)
    apply (div_le_div_iff₀ (hA n) (hA (n + 1))).mpr
    rw [hA_next, mul_comm (A n), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hA n).le
    nlinarith [hcast_shift n, hpow n]
  have hindex (n : ℕ) : n ≤ shiftSum j n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [shiftSum, Finset.sum_range_succ] at *
      have := hj n
      omega
  have hAtop : Tendsto A atTop atTop := by
    apply (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    exact tendsto_atTop_mono hindex tendsto_id
  have hlower : Tendsto lower atTop (𝓝 ((m : ℝ) / d)) := by
    have ht := hlim.sub (tendsto_inv_atTop_zero.comp hAtop)
    simp only [sub_zero] at ht
    refine ht.congr fun n => ?_
    change (p n : ℝ) / A n - (A n)⁻¹ = ((p n : ℝ) - 1) / A n
    rw [sub_div, one_div]
  have hbounds (n : ℕ) :
      lower n ≤ (m : ℝ) / d ∧ (m : ℝ) / d < normalized p j n := by
    refine ⟨ge_of_tendsto hlower ((eventually_ge_atTop n).mono fun i hi => hlower_mono hi), ?_⟩
    refine lt_of_le_of_lt (le_of_tendsto hlim ((eventually_ge_atTop (n + 1)).mono
      fun i hi => hstrict.antitone hi)) (hstrict (Nat.lt_succ_self n))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcross (n : ℕ) :
      m * 2 ^ shiftSum j n < d * p n ∧ d * p n ≤ m * 2 ^ shiftSum j n + d := by
    obtain ⟨hlo, hup⟩ := hbounds n
    change ((p n : ℝ) - 1) / A n ≤ (m : ℝ) / d at hlo
    change (m : ℝ) / d < (p n : ℝ) / A n at hup
    have h1 := (div_lt_div_iff₀ hd' (hA n)).mp hup
    have h2 := (div_le_div_iff₀ (hA n) hd').mp hlo
    constructor
    · exact_mod_cast (show (m : ℝ) * (2 : ℝ) ^ shiftSum j n < (d : ℝ) * (p n : ℝ) by
        simpa [A, mul_comm] using h1)
    · exact_mod_cast (show (d : ℝ) * (p n : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ shiftSum j n + d by
        dsimp [A] at h2
        nlinarith)
  let r (n : ℕ) := d * p n - m * 2 ^ shiftSum j n
  have hr (n : ℕ) : 0 < r n ∧ r n ≤ d := by
    have := hcross n
    dsimp [r]
    omega
  have hrepr (n : ℕ) : r n + m * 2 ^ shiftSum j n = d * p n :=
    Nat.sub_add_cancel (hcross n).1.le
  apply no_bounded_remainders p j r d hprime hlarge hj hshift hr
  intro n
  have h1 := congrArg (fun x : ℕ => x * 2 ^ j n) (hrepr n)
  have h2 := congrArg (fun x : ℕ => d * x) (hshift n)
  have h3 := hrepr (n + 1)
  rw [shiftSum, Finset.sum_range_succ, pow_add] at h3
  simp only [mul_add, add_mul, mul_one] at h1 h2
  have ha : m * (2 ^ shiftSum j n * 2 ^ j n) = m * 2 ^ shiftSum j n * 2 ^ j n := by ring
  have hb : d * (2 ^ j n * p n) = d * p n * 2 ^ j n := by ring
  rw [ha] at h3
  rw [hb] at h2
  rw [mul_comm (2 ^ j n) (r n)]
  omega

structure BoundedPrefix (p₀ r₀ d n : ℕ) where
  p : ℕ → ℕ
  j : ℕ → ℕ
  r : ℕ → ℕ
  p_zero : p 0 = p₀
  r_zero : r 0 = r₀
  prime : ∀ i ≤ n, (p i).Prime
  large : ∀ i ≤ n, 2 < p i
  rem_bounds : ∀ i ≤ n, 0 < r i ∧ r i ≤ d
  jump_pos : ∀ i < n, 0 < j i
  p_step : ∀ i < n, p (i + 1) + 1 = 2 ^ j i * p i
  r_step : ∀ i < n, r (i + 1) + d = 2 ^ j i * r i

lemma prefixes_agree {p₀ r₀ d n m : ℕ}
    (C : BoundedPrefix p₀ r₀ d n) (D : BoundedPrefix p₀ r₀ d m)
    {i : ℕ} (hi : i ≤ n) (hi' : i ≤ m) : C.p i = D.p i ∧ C.r i = D.r i := by
  induction i with
  | zero => simp [C.p_zero, D.p_zero, C.r_zero, D.r_zero]
  | succ i ih =>
    obtain ⟨hp, hr⟩ := ih (by omega) (by omega)
    have hc := C.r_step i (by omega)
    have hd := D.r_step i (by omega)
    have hj := jump_unique (C.rem_bounds _ hi).1 (D.rem_bounds _ hi').1
      (C.rem_bounds _ hi).2 (D.rem_bounds _ hi').2 hc (by simpa only [hr] using hd)
    have hC := C.p_step i (by omega)
    rw [hp, hj, ← D.p_step i (by omega)] at hC
    rw [hr, hj, ← hd] at hc
    exact ⟨by omega, by omega⟩

theorem some_prefix_impossible (p₀ r₀ d : ℕ) :
    ∃ n, ¬ Nonempty (BoundedPrefix p₀ r₀ d n) := by
  classical
  by_contra! h
  let C (n : ℕ) : BoundedPrefix p₀ r₀ d n := Classical.choice (h n)
  let p (i : ℕ) := (C i).p i
  let j (i : ℕ) := (C (i + 1)).j i
  let r (i : ℕ) := (C i).r i
  refine no_bounded_remainders p j r d
    (fun i => (C i).prime i le_rfl) (fun i => (C i).large i le_rfl)
    (fun i => (C (i + 1)).jump_pos i (Nat.lt_succ_self _)) ?_
    (fun i => (C i).rem_bounds i le_rfl) ?_
  · intro i
    have he := (prefixes_agree (C i) (C (i + 1)) le_rfl (Nat.le_succ _)).1
    simpa only [p, j, he] using (C (i + 1)).p_step i (Nat.lt_succ_self _)
  · intro i
    have he := (prefixes_agree (C i) (C (i + 1)) le_rfl (Nat.le_succ _)).2
    simpa only [r, j, he] using (C (i + 1)).r_step i (Nat.lt_succ_self _)

theorem bounded_total_jump (p₀ r₀ d B : ℕ) :
    ∃ K, ∀ (p j r : ℕ → ℕ) (L : ℕ), p 0 = p₀ → r 0 = r₀ →
      (∀ i ≤ L, (p i).Prime ∧ 2 < p i ∧ 0 < r i) →
      (∀ i < L, 0 < j i ∧ p (i + 1) + 1 = 2 ^ j i * p i ∧
        r (i + 1) + d = 2 ^ j i * r i) →
      r L ≤ B → shiftSum j L ≤ K := by
  obtain ⟨n, hn⟩ := some_prefix_impossible p₀ r₀ d
  refine ⟨(n + B) * (max d B + d), ?_⟩
  intro p j r L hp₀ hr₀ hp hj hB
  have grow (i k : ℕ) (hik : i + k ≤ L) (hi : d < r i) : r i + k ≤ r (i + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi' := ih (by omega)
      obtain ⟨hjump, _, hs⟩ := hj (i + k) (by omega)
      have h₂ := Nat.mul_le_mul_right (r (i + k)) (shift_ge_two hjump)
      rw [← hs] at h₂
      simpa only [Nat.add_succ] using
        (show r i + (k + 1) ≤ r (i + k + 1) by omega)
  have hL : L < n + B := by
    by_contra! hL
    have hr_le (i : ℕ) (hi : i ≤ n) : r i ≤ d := by
      by_contra! hh
      have hg := grow i (L - i) (by omega) hh
      rw [Nat.add_sub_of_le (by omega : i ≤ L)] at hg
      omega
    apply hn
    exact ⟨{
      p := p, j := j, r := r, p_zero := hp₀, r_zero := hr₀
      prime := fun i hi => (hp i (by omega)).1
      large := fun i hi => (hp i (by omega)).2.1
      rem_bounds := fun i hi => ⟨(hp i (by omega)).2.2, hr_le i hi⟩
      jump_pos := fun i hi => (hj i (by omega)).1
      p_step := fun i hi => (hj i (by omega)).2.1
      r_step := fun i hi => (hj i (by omega)).2.2
    }⟩
  have hr_le (i : ℕ) (hi : i ≤ L) : r i ≤ max d B := by
    by_cases h : d < r i
    · have hg := grow i (L - i) (by omega) h
      rw [Nat.add_sub_of_le hi] at hg
      exact (show r i ≤ B by omega).trans (le_max_right ..)
    · exact (le_of_not_gt h).trans (le_max_left ..)
  have hsum : shiftSum j L ≤ L * (max d B + d) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range L, (max d B + d) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hs := (hj i hi').2.2
        have hri := (hp i hi'.le).2.2
        have h := Nat.mul_le_mul_left (2 ^ j i) hri
        change 2 ^ j i * 1 ≤ _ at h
        rw [mul_one, ← hs] at h
        exact Nat.lt_two_pow_self.le.trans (h.trans (Nat.add_le_add_right (hr_le _ (by omega)) d))
      _ = _ := by simp
  exact hsum.trans (Nat.mul_le_mul_right _ hL.le)

theorem normalized_endpoint_bound (p₀ m d B : ℕ) (hBpos : 0 < B) :
    ∃ K, ∀ (p j : ℕ → ℕ) (L : ℕ), p 0 = p₀ →
      (∀ i ≤ L, (p i).Prime ∧ 2 < p i) →
      (∀ i < L, 0 < j i ∧ p (i + 1) + 1 = 2 ^ j i * p i) →
      d * p L = m * 2 ^ shiftSum j L + B → shiftSum j L ≤ K := by
  obtain ⟨K, hK⟩ := bounded_total_jump p₀ (d * p₀ - m) d B
  refine ⟨K, ?_⟩
  intro p j L hp₀ hp hj hEnd
  let R (i : ℕ) : ℤ := (d : ℤ) * p i - m * (2 : ℤ) ^ shiftSum j i
  have hRstep (i : ℕ) (hi : i < L) : R (i + 1) + d = (2 : ℤ) ^ j i * R i := by
    have h := (hj i hi).2
    have h' : (p (i + 1) : ℤ) + 1 = (2 : ℤ) ^ j i * p i := by exact_mod_cast h
    dsimp [R]
    rw [shiftSum, Finset.sum_range_succ, pow_add]
    linear_combination (d : ℤ) * h'
  have hREnd : R L = B := by
    have hx : (d : ℤ) * p L = m * (2 : ℤ) ^ shiftSum j L + B := by exact_mod_cast hEnd
    dsimp [R]
    omega
  have hRpos (i : ℕ) (hi : i ≤ L) : 0 < R i := by
    induction hi using Nat.decreasingInduction with
    | of_succ i hi ih =>
      have hx := hRstep i hi
      by_contra! h
      have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ j i := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos hpow h
      omega
    | self => rw [hREnd]; exact_mod_cast hBpos
  let r (i : ℕ) := (R i).toNat
  have hr (i : ℕ) (hi : i ≤ L) : (r i : ℤ) = R i :=
    Int.toNat_of_nonneg (hRpos i hi).le
  apply hK p j r L hp₀
  · have hx : (d : ℤ) * (p₀ : ℤ) = ((d * p₀ : ℕ) : ℤ) := by norm_cast
    simp only [r, R, hp₀, shiftSum, range_zero, sum_empty, pow_zero, mul_one]
    rw [hx]
    omega
  · intro i hi
    have hpos := hRpos i hi
    rw [← hr i hi] at hpos
    exact ⟨(hp i hi).1, (hp i hi).2, by exact_mod_cast hpos⟩
  · intro i hi
    obtain ⟨hpos, hnext⟩ := hj i hi
    refine ⟨hpos, hnext, ?_⟩
    have hx := hRstep i hi
    rw [← hr i hi.le, ← hr (i + 1) (by omega)] at hx
    exact_mod_cast hx
  · dsimp [r]
    rw [hREnd, Int.toNat_natCast]

lemma two_adic_odd_part {s c : ℕ} (hc : Odd c) :
    padicValNat 2 (2 ^ s * c) = s := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) hc.pos.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]

theorem exponents_bounded_for_one_chain (p₀ A D s t : ℕ) (hA : Odd A) (hD : Odd D) :
    ∃ K, ∀ (p j : ℕ → ℕ) (L a : ℕ), p 0 = p₀ → 0 < a →
      (∀ i ≤ L, (p i).Prime ∧ 2 < p i) →
      (∀ i < L, 0 < j i ∧ p (i + 1) + 1 = 2 ^ j i * p i) →
      2 ^ (s + shiftSum j L) * (A * (2 ^ a + 1)) = 2 ^ (t + a) * (D * p L) →
      a ≤ K := by
  obtain ⟨K, hK⟩ := normalized_endpoint_bound p₀ (2 ^ s * A) (2 ^ t * D)
    (2 ^ t * A) (Nat.mul_pos (by positivity) hA.pos)
  refine ⟨s + K, ?_⟩
  intro p j L a hp₀ ha hp hj he
  have hSeed : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha.ne').add_odd odd_one
  have hLast : Odd (p L) := (hp L le_rfl).1.odd_of_ne_two (by have := (hp L le_rfl).2; omega)
  have heq := congrArg (padicValNat 2) he
  rw [two_adic_odd_part (hA.mul hSeed), two_adic_odd_part (hD.mul hLast)] at heq
  rw [heq] at he
  have hOdd := Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hPow : 2 ^ t * 2 ^ a = 2 ^ s * 2 ^ shiftSum j L := by rw [← pow_add, ← pow_add, heq]
  have hEnd : (2 ^ t * D) * p L = (2 ^ s * A) * 2 ^ shiftSum j L + 2 ^ t * A := by
    calc
      _ = 2 ^ t * (D * p L) := Nat.mul_assoc ..
      _ = 2 ^ t * (A * (2 ^ a + 1)) := by rw [← hOdd]
      _ = (2 ^ t * 2 ^ a) * A + 2 ^ t * A := by ring
      _ = _ := by rw [hPow]; ring
  have := hK p j L hp₀ hp hj hEnd
  omega

end OMA.PrimeShiftLimit

open Finset

namespace OMA.SynchronizedPrimeShifts

abbrev shiftSum (j : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, j i

lemma shift_ge_two {j : ℕ} (hj : 0 < j) : 2 ≤ 2 ^ j := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj

lemma chain_size (p j : ℕ → ℕ) (L : ℕ) (hstart : 2 ≤ p 0)
    (hj : ∀ n < L, 0 < j n)
    (hp : ∀ n < L, p (n + 1) + 1 = 2 ^ j n * p n) :
    2 ^ shiftSum j L + 1 ≤ p L ∧ p L ≤ p 0 * 2 ^ shiftSum j L := by
  induction L with
  | zero => simpa [shiftSum] using hstart
  | succ L ih =>
    have he := hp L (Nat.lt_succ_self _)
    obtain ⟨hlo, hhi⟩ := ih
      (fun n hn => hj n (Nat.lt_trans hn (Nat.lt_succ_self _)))
      (fun n hn => hp n (Nat.lt_trans hn (Nat.lt_succ_self _)))
    have hpow := shift_ge_two (hj L (Nat.lt_succ_self _))
    have hl : 2 ^ shiftSum j L * 2 ^ j L + 2 ≤ p (L + 1) + 1 := by
      calc
        _ ≤ 2 ^ shiftSum j L * 2 ^ j L + 2 ^ j L := Nat.add_le_add_left hpow _
        _ = 2 ^ j L * (2 ^ shiftSum j L + 1) := by ring
        _ ≤ 2 ^ j L * p L := Nat.mul_le_mul_left _ hlo
        _ = _ := he.symm
    have hu : p (L + 1) + 1 ≤ p 0 * (2 ^ shiftSum j L * 2 ^ j L) := by
      calc
        _ = 2 ^ j L * p L := he
        _ ≤ 2 ^ j L * (p 0 * 2 ^ shiftSum j L) := Nat.mul_le_mul_left _ hhi
        _ = _ := by ring
    rw [show shiftSum j (L + 1) = shiftSum j L + j L from Finset.sum_range_succ _ _, pow_add]
    exact ⟨by omega, by omega⟩


end OMA.SynchronizedPrimeShifts

open Finset

namespace OMA.AsynchronousPrimeShifts

lemma absorb_bounded_chain (p₀ D s t b V : ℕ) (hD : Odd D) :
    ∃ K, ∀ (p j : ℕ → ℕ) (L a r u : ℕ), p 0 = p₀ → 0 < a →
      r ≤ b → u ≤ V → Odd u →
      (∀ i ≤ L, (p i).Prime ∧ 2 < p i) →
      (∀ i < L, 0 < j i ∧ p (i + 1) + 1 = 2 ^ j i * p i) →
      2 ^ (s + r + OMA.PrimeShiftLimit.shiftSum j L) * (2 ^ a + 1) =
        2 ^ (t + a) * ((D * u) * p L) → a ≤ K := by
  classical
  let W := (range (b + 1)).product (range (V + 1))
  let bound (pair : ℕ × ℕ) : ℕ :=
    if h : Odd pair.2 then Classical.choose
      (OMA.PrimeShiftLimit.exponents_bounded_for_one_chain p₀ 1 (D * pair.2)
        (s + pair.1) t odd_one (hD.mul h))
    else 0
  refine ⟨W.sup bound, ?_⟩
  intro p j L a r u hp₀ ha hr hu hodd hp hj hbal
  have hsmall : a ≤ bound (r, u) := by
    simp only [bound, dif_pos hodd]
    exact Classical.choose_spec (OMA.PrimeShiftLimit.exponents_bounded_for_one_chain
      p₀ 1 (D * u) (s + r) t odd_one (hD.mul hodd)) p j L a hp₀ ha hp hj
        (by simpa only [one_mul] using hbal)
  have hmem : (r, u) ∈ W :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  exact hsmall.trans (Finset.le_sup hmem)


end OMA.AsynchronousPrimeShifts

open Finset

namespace OMA.ExceptionAlgebra

lemma two_untouched {q m A B C : ℕ} (pr : q.Prime) (eq : A*B*C=q*m) : B∣m ∨ C∣m := by
  by_cases d : q ∣ B
  · obtain ⟨v,hv⟩ := d
    have cancel : q*(A*v*C)=q*m := by rw [←eq,hv]; ring
    have same := Nat.eq_of_mul_eq_mul_left pr.pos cancel
    exact Or.inr (same ▸ dvd_mul_left C _)
  · have div : B∣q*m := eq ▸ (dvd_mul_of_dvd_left (dvd_mul_left B A) C)
    exact Or.inl ((pr.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left div)

lemma three_factors {p r m X Y Z : ℕ} (hp : p.Prime) (hr : r.Prime)
    (eq : X*Y*Z=p*r*m) : X∣m ∨ Y∣m ∨ Z∣m := by
  have div : p ∣ X*Y*Z := eq ▸ dvd_mul_of_dvd_left (dvd_mul_right p r) m
  rcases (hp.dvd_mul.mp div).elim (fun h => (hp.dvd_mul.mp h).imp_left Or.inl) (fun h => Or.inl (Or.inr h)) with (d|d)|d
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*Y*Z)=p*(r*m) := by rw [←mul_assoc,←mul_assoc,←hw,eq]; ring
    exact Or.inr (two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel))
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*X*Y)=p*(r*m) := by
      calc _ = X*Y*Z := by rw [hw]; ring
           _ = _ := eq.trans (mul_assoc _ _ _)
    rcases two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*X*Z)=p*(r*m) := by
      calc _ = X*Y*Z := by rw [hw]; ring
           _ = _ := eq.trans (mul_assoc _ _ _)
    rcases two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

lemma big_odd_quotient {x s : ℕ} (hx : 2 ≤ x) (hs : 3 ≤ s) (odd : Odd s) :
    ∃ A : ℕ, x^s+1=(x+1)*A ∧ x+1 ≤ A := by
  obtain ⟨A,hA⟩ := (show x+1 ∣ x^s+1 by simpa using odd.nat_add_dvd_pow_add_pow x 1)
  refine ⟨A,hA,?_⟩
  have mono := Nat.pow_le_pow_right (by omega : 0<x) hs
  have sq : (x+1)*(x+1) ≤ x^3+1 := by
    nlinarith [Nat.mul_le_mul_right (x*x) hx, Nat.mul_le_mul_right x hx]
  have h : (x+1)*(x+1) ≤ (x+1)*A := by omega
  exact Nat.le_of_mul_le_mul_left h (by omega)

lemma seed_cofactor_lower {b s t p r m : ℕ} (hb : 1 ≤ b) (os : Odd s) (ot : Odd t)
    (hs : 3 ≤ s) (ht : 3 ≤ t) (pp : p.Prime) (rp : r.Prime)
    (seed : 2^(b*s*t)+1=p*r*m) : 2^b+1 ≤ m := by
  let x := 2^b
  have bx : 2 ≤ x := Nat.le_pow (by omega : 0<b)
  obtain ⟨Y,hY,lY⟩ := big_odd_quotient bx hs os
  have step : x ≤ x^s := by simpa using (Nat.pow_le_pow_right (by omega : 0<x) (by omega : 1 ≤ s))
  obtain ⟨Z,hZ,lZ⟩ := big_odd_quotient (bx.trans step) ht ot
  have eq : (x+1)*Y*Z=p*r*m := by
    rw [←hY,←hZ]
    simpa only [x,pow_mul] using seed
  have mp : 0 < m := by
    by_contra! h
    have zero : m=0 := by omega
    simp [zero] at seed
  rcases three_factors pp rp eq with h|h|h
  · exact Nat.le_of_dvd mp h
  · exact lY.trans (Nat.le_of_dvd mp h)
  · exact (Nat.succ_le_succ step).trans (lZ.trans (Nat.le_of_dvd mp h))

lemma two_factor_partition {X Y p r D : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hD : 0 < D) (hx : D < X) (hy : D < Y)
    (hseed : X * Y = p * r * D) :
    ∃ U V : ℕ, U * V = D ∧
      ((X = p * U ∧ Y = r * V) ∨ (X = r * U ∧ Y = p * V)) := by
  have aux {X Y p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hy : D < Y)
      (he : X * Y = p * r * D) (hd : p ∣ X) :
      ∃ U V : ℕ, U * V = D ∧ X = p * U ∧ Y = r * V := by
    obtain ⟨U, hU⟩ := hd
    have h₁ : U * Y = r * D := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * (U * Y) = X * Y := by rw [hU, mul_assoc]
        _ = p * r * D := he
        _ = p * (r * D) := by ring
    have hnot : ¬ r ∣ U := by
      rintro ⟨u, hu⟩
      rw [hu, mul_assoc] at h₁
      have huD := Nat.eq_of_mul_eq_mul_left hr.pos h₁
      exact (not_le_of_gt hy) (Nat.le_of_dvd hD (huD ▸ dvd_mul_left Y u))
    have hY : r ∣ Y := (hr.dvd_mul.mp (h₁ ▸ dvd_mul_right r D)).resolve_left hnot
    obtain ⟨V, hV⟩ := hY
    refine ⟨U, V, ?_, hU, hV⟩
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    simpa [hV, mul_left_comm] using h₁
  have hdiv : p ∣ X * Y := hseed ▸ (dvd_mul_right p r).mul_right D
  rcases hp.dvd_mul.mp hdiv with hd | hd
  · obtain ⟨U,V,hUV, hX,hY⟩ := aux hp hr hy hseed hd
    exact ⟨U,V,hUV,Or.inl ⟨hX,hY⟩⟩
  · have hrev : Y * X = p * r * D := by simpa [mul_comm Y X] using hseed
    obtain ⟨U,V,hUV,hY,hX⟩ := aux hp hr hx hrev hd
    exact ⟨V,U,by simpa [mul_comm V U] using hUV,Or.inr ⟨hX,hY⟩⟩

lemma cofactor_odd_part_shape {b ℓ p r : ℕ} (hb : 0 < b) (hl : 2 ^ b + 1 < ℓ)
    (hp : p.Prime) (hr : r.Prime)
    (hseed : 2 ^ (b * ℓ) + 1 = p * r * (2 ^ b + 1)) :
    ∃ u q : ℕ, b = 2 ^ u * q ∧ Odd q ∧ (q = 1 ∨ q.Prime) := by
  let u := b.factorization 2
  let q := ordCompl[2] b
  have he : b = 2 ^ u * q := (Nat.ordProj_mul_ordCompl_eq_self b 2).symm
  have hq : Odd q := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hb.ne'
  refine ⟨u,q,he,hq,?_⟩
  by_cases hq1 : q = 1
  · exact Or.inl hq1
  right
  by_contra hqp
  obtain ⟨s,hs,hs1,hsq⟩ := Nat.exists_dvd_of_not_prime (by have := hq.pos; omega) hqp
  obtain ⟨t,ht⟩ := hs
  obtain ⟨hso,hto⟩ := Nat.odd_mul.mp (ht ▸ hq)
  have hs3 : 3 ≤ s := by obtain ⟨w,hw⟩ := hso; omega
  have ht3 : 3 ≤ t := by
    obtain ⟨w,hw⟩ := hto
    by_contra! ht'
    have : t = 1 := by omega
    rw [ht, this, mul_one] at hsq
    exact hsq rfl
  have hEq : b * ℓ = (2 ^ u * ℓ) * s * t := by rw [he,ht]; ring
  have h := seed_cofactor_lower (b := 2 ^ u * ℓ) (Nat.mul_pos (Nat.two_pow_pos _) ((Nat.zero_le _).trans_lt hl)) hso hto hs3 ht3 hp hr
    (by rwa [← hEq])
  have hle : ℓ ≤ 2 ^ u * ℓ := by
    have hd := Nat.mul_le_mul_right ℓ (Nat.two_pow_pos u)
    simpa using hd
  have ht₂ : ℓ < 2 ^ (2 ^ u * ℓ) := (Nat.lt_two_pow_self (n := ℓ)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  omega


lemma not_twice_composite_factor_shape {q ℓ p r : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hℓ : Odd ℓ) (hl : 2 ^ (2 * q) + 1 < ℓ) (hp : p.Prime) (hr : r.Prime)
    (hseed : 2 ^ ((2 * q) * ℓ) + 1 = p * r * (2 ^ (2 * q) + 1)) : False := by
  let D : ℕ := 2 ^ (2 * q) + 1
  let N := q * ℓ
  let t := (N + 1) / 2
  let A : ℕ := 2 ^ N
  let B : ℕ := 2 ^ t
  let U : ℕ := A + B + 1
  let V : ℕ := A + 1 - B
  let W : ℕ := 2 ^ (2 * ℓ) + 1
  have hND : 3 * ℓ ≤ N := Nat.mul_le_mul_right _ hq3
  have hN3 : 3 ≤ N := by
    have hpos : 0 < ℓ := (Nat.zero_le _).trans_lt hl
    omega
  have hNodd : Odd N := hq.mul hℓ
  have ht : 2 * t = N + 1 := by
    obtain ⟨z, hz⟩ := hNodd
    dsimp [t]
    omega
  have hBq : B^2 = 2 * A := by
    dsimp [A, B]
    rw [← pow_mul, mul_comm t 2, ht, pow_succ, mul_comm]
  have hB : B ≤ 2 ^ (N - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hA : A = 2 ^ (N - 1) * 2 := by
    dsimp [A]
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hUV : U * V = 2 ^ (2 * N) + 1 := by
    have hsplit := Nat.sq_sub_sq (A + 1) B
    have hu : A + 1 + B = U := by dsimp [U]; omega
    rw [hu, hBq] at hsplit
    change (A + 1) ^ 2 - 2 * A = U * V at hsplit
    have hsq : (A + 1)^2 = A^2 + 2*A + 1 := by ring
    rw [hsq] at hsplit
    have hsub : A ^ 2 + 2 * A + 1 - 2 * A = A^2+1 := by omega
    rw [hsub] at hsplit
    rw [mul_comm 2 N, pow_mul]
    exact hsplit.symm
  have hDW : D * W < 2 ^ (N - 1) := by
    have hexp : 2*q + 2 ≤ ℓ - 1 := by
      have h := Nat.lt_two_pow_self (n := 2*q)
      omega
    have hpow : 2 ^ (2*q+2) ≤ 2 ^ (ℓ-1) := Nat.pow_le_pow_right (by decide) hexp
    rw [pow_add] at hpow
    have hsmall : 2 * D < 2 ^ (ℓ - 1) := by
      dsimp [D]
      have h0 : (2 : ℕ) < 2 ^ (2*q) := by
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*q by omega)
        norm_num at hp
        omega
      omega
    have h₂ : W ≤ 2 * 2 ^ (2 * ℓ) := by dsimp [W]; have := Nat.two_pow_pos (2*ℓ); omega
    calc
      D * W ≤ D * (2 * 2 ^ (2*ℓ)) := Nat.mul_le_mul_left _ h₂
      _ = 2 * D * 2 ^ (2*ℓ) := by ring
      _ < 2 ^ (ℓ-1) * 2 ^ (2*ℓ) :=
        Nat.mul_lt_mul_of_pos_right hsmall (Nat.two_pow_pos _)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hU : D * W < U := hDW.trans_le (by
    dsimp only [U]
    rw [hA, Nat.mul_two]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hV : D * W < V := hDW.trans_le (by
    dsimp only [V]
    rw [hA, Nat.mul_two]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hB _).trans (Nat.le_add_right _ _)))
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hDle : D ≤ D * W := by simpa using Nat.mul_le_mul_left D hW
  have hProd : U * V = p * r * D := by
    rw [hUV]
    simpa [N, D, mul_assoc] using hseed
  obtain ⟨u,v, huv, huv'⟩ := two_factor_partition hp hr hD
    (hDle.trans_lt hU) (hDle.trans_lt hV) hProd
  have hu : u ≤ D := Nat.le_of_dvd hD ⟨v,huv.symm⟩
  have hv : v ≤ D := Nat.le_of_dvd hD ⟨u,by simpa [mul_comm v u] using huv.symm⟩
  have hgt {x y d : ℕ} (h : x = y*d) (hd : d ≤ D) (hx : D*W < x) : W < y := by
    by_contra! hh
    have hlim := Nat.mul_le_mul hh hd
    rw [← h, mul_comm W D] at hlim
    omega
  have ⟨hpW,hrW⟩ : W < p ∧ W < r := by
    rcases huv' with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨hgt h1 hu hU, hgt h2 hv hV⟩
    · exact ⟨hgt h2 hv hV, hgt h1 hu hU⟩
  have hWdvd : W ∣ p*r*D := by
    rw [← hseed, show (2*q)*ℓ = (2*ℓ)*q by ring, pow_mul]
    simpa [W] using hq.nat_add_dvd_pow_add_pow (x := 2 ^ (2*ℓ)) (y := 1)
  have hcp : W.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hpW) (Nat.le_of_dvd hW h))).symm
  have hcr : W.Coprime r := (hr.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hrW) (Nat.le_of_dvd hW h))).symm
  have hwD := hcr.dvd_of_dvd_mul_left (hcp.dvd_of_dvd_mul_left
    (by simpa only [mul_assoc] using hWdvd))
  have hDsmall : D < W := by
    have hND : 2 * q < 2 * ℓ := by
      have h := Nat.lt_two_pow_self (n := 2*q)
      omega
    exact Nat.succ_lt_succ (Nat.pow_lt_pow_right (by decide : 1 < 2) hND)
  exact (not_le_of_gt hDsmall) (Nat.le_of_dvd hD hwD)


end OMA.ExceptionAlgebra

open Finset

namespace OMA.AsynchronousPrimeShifts

lemma odd_finset_prod {ι : Type*} {I : Finset ι} {p : ι → ℕ}
    (hp : ∀ i ∈ I, Odd (p i)) : Odd (∏ i ∈ I, p i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi]
    exact (hp i (mem_insert_self i I)).mul (ih fun j hj => hp j (mem_insert_of_mem hj))

private lemma odd_modulus_dvd_base_layer {D b m : ℕ} (hD : Odd D) (hm : Odd m)
    (hrough : D < m.minFac) (hd : D ∣ 2^(b*m)+1) : D ∣ 2^b+1 := by
  let : NeZero D := ⟨hD.pos.ne'⟩
  have hcop : (2 : ℕ).Coprime D := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => Nat.not_even_iff_odd.mpr hD (even_iff_two_dvd.mpr h))
  let z : (ZMod D)ˣ := -((ZMod.unitOfCoprime 2 hcop)^b)
  have hz : (z : ZMod D) = -((2 : ZMod D)^b) := by
    simp [z, ZMod.coe_unitOfCoprime]
  have hd' : (2 : ZMod D)^(b*m)+1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ D).mpr hd
  have hzpow : z^m = 1 := by
    apply Units.ext
    change (z : ZMod D)^m = 1
    rw [hz, hm.neg_pow, ← pow_mul]
    have he : (2 : ZMod D)^(b*m) = -1 := eq_neg_of_add_eq_zero_left hd'
    rw [he, neg_neg]
  have htot : D.totient < m.minFac := (Nat.totient_le D).trans_lt hrough
  have hco : m.Coprime D.totient := Nat.coprime_of_lt_minFac
    (Nat.totient_pos.mpr hD.pos).ne' htot
  have horder : orderOf z ∣ D.totient := by
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have hdiv : orderOf z ∣ 1 := by
    rw [← hco.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzpow) horder
  have hzi : z = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdiv)
  have hcast : (2 : ZMod D)^b + 1 = 0 := by
    rw [hzi] at hz
    have h : (2 : ZMod D)^b = -1 := by simpa using congrArg Neg.neg hz.symm
    rw [h, neg_add_cancel]
  exact (ZMod.natCast_eq_zero_iff _ D).mp (by exact_mod_cast hcast)

/-- When the least prime factor of the multiplier is large, the small prime
endpoints account for the entire base layer, including multiplicities. -/
theorem small_terminal_product_for_rough_multiplier {ι : Type*} (I : Finset ι)
    {D b m : ℕ} (hD : Odd D) (hm : Odd m)
    (hrough : D*(2^b+1)^I.card < m.minFac) (p : ι → ℕ)
    (hp : ∀ i ∈ I, (p i).Prime) (hpOdd : ∀ i ∈ I, Odd (p i))
    (hbal : D * ∏ i ∈ I, p i = 2^(b*m)+1) :
    D * (∏ i ∈ I.filter fun i => p i ≤ 2^b+1, p i) = 2^b+1 := by
  let B := 2^b+1
  let S := I.filter (fun i => p i ≤ B)
  let T := I.filter (fun i => ¬ p i ≤ B)
  let C := D * ∏ i ∈ S, p i
  have hC : Odd C := hD.mul (odd_finset_prod fun i hi => hpOdd i (mem_filter.mp hi).1)
  have hbound : C ≤ D * B ^ I.card := Nat.mul_le_mul_left _ (calc
    _ ≤ ∏ _ ∈ S, B := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun i hi => (mem_filter.mp hi).2)
    _ = B ^ S.card := Finset.prod_const _
    _ ≤ B ^ I.card := Nat.pow_le_pow_right (by dsimp [B]; positivity)
      (Finset.card_le_card (Finset.filter_subset _ _)))
  have hprod : C * ∏ i ∈ T, p i = 2^(b*m)+1 := by
    change D * (∏ i ∈ S, p i) * (∏ i ∈ T, p i) = _
    rw [mul_assoc, Finset.prod_filter_mul_prod_filter_not]
    exact hbal
  have hCB : C ∣ B := odd_modulus_dvd_base_layer hC hm (hbound.trans_lt hrough)
    ⟨_, hprod.symm⟩
  have hcop : B.Coprime (∏ i ∈ T, p i) := by
    apply Nat.coprime_of_dvd
    intro q hq hqB hqProd
    obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff p).mp hqProd
    have he := (Nat.prime_dvd_prime_iff_eq hq (hp i (mem_filter.mp hi).1)).mp hqi
    rw [he] at hqB
    exact (mem_filter.mp hi).2 (Nat.le_of_dvd (by dsimp [B]; positivity) hqB)
  have hBC : B ∣ C := by
    apply hcop.dvd_of_dvd_mul_right
    rw [hprod, pow_mul]
    simpa [B] using hm.nat_add_dvd_pow_add_pow (x := 2^b) (y := 1)
  exact Nat.dvd_antisymm hCB hBC

end OMA.AsynchronousPrimeShifts

open Finset
open scoped ArithmeticFunction.Omega

namespace OMA.AsynchronousPrimeShifts

private lemma odd_power_big_factors {x B : ℕ} (hx : 2 ≤ x) (hBx : B < x) :
    ∀ q : ℕ, Odd q → ∃ F : List ℕ, F.length = Ω q + 1 ∧
      (∀ n ∈ F, B < n ∧ 0 < n) ∧ F.prod = x^q+1 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro ho
    by_cases hq : q = 1
    · subst q
      refine ⟨[x+1], by simp, ?_, by simp⟩
      intro n hn
      simp only [List.mem_singleton] at hn
      subst n
      omega
    obtain ⟨s,hs,hsq⟩ := Nat.exists_prime_and_dvd hq
    obtain ⟨t,ht⟩ := hsq
    have htpos : 0 < t := by
      by_contra! h
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      exact ho.pos.ne' ht
    have htq : t < q := by
      have htwo := Nat.mul_le_mul_right t hs.two_le
      omega
    obtain ⟨hso,hto⟩ := Nat.odd_mul.mp (ht ▸ ho)
    have hs3 : 3 ≤ s := by
      obtain ⟨d,hd⟩ := hso
      have := hs.two_le
      omega
    obtain ⟨F,hF,hsizes,hprod⟩ := ih t htq hto
    have hxt : x ≤ x^t := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x) htpos
    obtain ⟨Y,hY,hYL⟩ := OMA.ExceptionAlgebra.big_odd_quotient (hx.trans hxt) hs3 hso
    refine ⟨Y::F, ?_, ?_, ?_⟩
    · rw [List.length_cons, hF, ht, ArithmeticFunction.cardFactors_mul hs.ne_zero htpos.ne',
        ArithmeticFunction.cardFactors_apply_prime hs]
      omega
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ⟨(hBx.trans_le hxt).trans_le ((Nat.le_succ _).trans hYL),
          ((by omega : 0 < x).trans_le hxt).trans_le ((Nat.le_succ _).trans hYL)⟩
      · exact hsizes n hn
    · rw [List.prod_cons, hprod, ht, mul_comm s t, pow_mul, hY, mul_comm]

private def largeFactorCount (B n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun q => decide (B < q))).length

private lemma largeFactorCount_mul (B : ℕ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    largeFactorCount B (n*m) = largeFactorCount B n + largeFactorCount B m := by
  unfold largeFactorCount
  rw [((Nat.perm_primeFactorsList_mul hn hm).filter _).length_eq, List.filter_append,
    List.length_append]

private lemma largeFactorCount_le (B n : ℕ) (hn : 0 < n) (hle : n ≤ B) :
    largeFactorCount B n = 0 := by
  unfold largeFactorCount
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hqm,hlt⟩ := List.mem_filter.mp hq
  exact (not_lt_of_ge ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hqm)).trans hle))
    (of_decide_eq_true hlt)

private lemma largeFactorCount_finset {ι : Type*} {B : ℕ}
    (T : Finset ι) (v : ι → ℕ) (hv : ∀ i ∈ T, (v i).Prime ∧ B < v i) :
    largeFactorCount B (∏ i ∈ T, v i) = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [largeFactorCount]
  | @insert i T hi ih =>
    have hiP := hv i (mem_insert_self i T)
    have hT (j : ι) (hj : j ∈ T) := hv j (mem_insert_of_mem hj)
    rw [prod_insert hi, largeFactorCount_mul B hiP.1.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j hj => (hT j hj).1.ne_zero),
      ih hT, card_insert_of_notMem hi]
    simp [largeFactorCount, Nat.primeFactorsList_prime hiP.1, hiP.2, Nat.add_comm]

private lemma largeFactorCount_pos_of_dvd {ι : Type*} {B x : ℕ}
    (hx : 0 < x) (hxB : B < x) (hB : 0 < B)
    (T : Finset ι) (v : ι → ℕ) (hv : ∀ i ∈ T, (v i).Prime ∧ B < v i)
    (hd : x ∣ B * ∏ i ∈ T, v i) : 1 ≤ largeFactorCount B x := by
  by_contra! h
  have hzero : largeFactorCount B x = 0 := by omega
  have hcop : x.Coprime (∏ i ∈ T, v i) := by
    apply Nat.coprime_of_dvd
    intro q hq hqx hqP
    obtain ⟨i,hi,hqi⟩ := (hq.prime.dvd_finsetProd_iff v).mp hqP
    have hEq := (Nat.prime_dvd_prime_iff_eq hq (hv i hi).1).mp hqi
    have hqmem := (Nat.mem_primeFactorsList hx.ne').mpr ⟨hq,hqx⟩
    have hsmall : q ∈ x.primeFactorsList.filter (fun n => decide (B < n)) :=
      List.mem_filter.mpr ⟨hqmem, by simpa [hEq] using (hv i hi).2⟩
    exact ((List.length_pos_of_mem hsmall).ne' hzero)
  exact (not_le_of_gt hxB) (Nat.le_of_dvd hB (hcop.dvd_of_dvd_mul_right hd))

private lemma largeFactorCount_list_lower {B : ℕ} (F : List ℕ)
    (hpos : ∀ n ∈ F, 0 < n) (hlarge : ∀ n ∈ F, 1 ≤ largeFactorCount B n) :
    F.length ≤ largeFactorCount B F.prod := by
  induction F with
  | nil => simp
  | cons n F ih =>
    have hn := hpos n (List.mem_cons_self ..)
    have hnlarge := hlarge n (List.mem_cons_self ..)
    have hF (d : ℕ) (hd : d ∈ F) := hpos d (List.mem_cons_of_mem n hd)
    have hFl (d : ℕ) (hd : d ∈ F) := hlarge d (List.mem_cons_of_mem n hd)
    rw [List.prod_cons, List.length_cons, largeFactorCount_mul B hn.ne'
      (by exact List.prod_ne_zero (fun hd => (hF 0 hd).ne' rfl))]
    have := ih hF hFl
    omega

/-- For a rough multiplier, the number of large terminals exceeds the
prime-factor multiplicity of the odd part of the fixed exponent. -/
theorem odd_part_lower_bound_for_large_terminals {ι : Type*} (I : Finset ι)
    {D b m : ℕ} (hD : Odd D) (hb : 0 < b) (hm : Odd m)
    (hrough : max (D*(2^b+1)^I.card) (2^b+1) < m.minFac)
    (p : ι → ℕ) (hp : ∀ i ∈ I, (p i).Prime) (hpOdd : ∀ i ∈ I, Odd (p i))
    (hbal : D * ∏ i ∈ I, p i = 2^(b*m)+1) :
    Ω (ordCompl[2] b) + 1 ≤ (I.filter (fun i => 2^b+1 < p i)).card := by
  let B := 2^b+1
  let S := I.filter (fun i => p i ≤ B)
  let T := I.filter (fun i => ¬ p i ≤ B)
  have hsplit : B * (∏ i ∈ T, p i) = 2^(b*m)+1 := by
    have hsmall : D * ∏ i ∈ S, p i = B :=
      small_terminal_product_for_rough_multiplier I hD hm
        ((le_max_left _ _).trans_lt hrough) p hp hpOdd hbal
    rw [← hsmall, mul_assoc, Finset.prod_filter_mul_prod_filter_not]
    exact hbal
  have hT : ∀ i ∈ T, (p i).Prime ∧ B < p i := fun i hi =>
    ⟨hp i (mem_filter.mp hi).1, lt_of_not_ge (mem_filter.mp hi).2⟩
  let u := b.factorization 2
  let q := ordCompl[2] b
  have hq : Odd q := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hb.ne'
  have hEq : b = 2^u*q := (Nat.ordProj_mul_ordCompl_eq_self b 2).symm
  have hmB : B < m := ((le_max_right _ _).trans_lt hrough).trans_le
    (Nat.le_of_dvd hm.pos (Nat.minFac_dvd _))
  let x : ℕ := 2^(2^u*m)
  have hx : 2 ≤ x := Nat.le_pow (Nat.mul_pos (Nat.two_pow_pos u) hm.pos)
  have hBx : B < x := hmB.trans
    ((Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_right (by decide)
      (by simpa using Nat.mul_le_mul_right m (Nat.two_pow_pos u))))
  obtain ⟨F,hflen,hfs,hfprod⟩ := odd_power_big_factors hx hBx q hq
  have hF : F.prod = B * ∏ i ∈ T, p i := by
    rw [hsplit, hfprod]
    dsimp only [x]
    rw [← pow_mul, hEq]
    congr 2
    ring
  have hB : 0 < B := by dsimp [B]; positivity
  have hflarge : F.length ≤ largeFactorCount B F.prod :=
    largeFactorCount_list_lower F (fun n hn => (hfs n hn).2) (fun n hn =>
      largeFactorCount_pos_of_dvd (hfs n hn).2 (hfs n hn).1 hB T p hT
        (hF ▸ List.dvd_prod hn))
  rw [hF, largeFactorCount_mul B hB.ne'
    (Finset.prod_ne_zero_iff.mpr fun i hi => (hT i hi).1.ne_zero),
    largeFactorCount_le B B hB le_rfl, zero_add, largeFactorCount_finset T p hT, hflen] at hflarge
  simpa only [T, not_le] using hflarge

end OMA.AsynchronousPrimeShifts

open Finset
open scoped ArithmeticFunction.Omega

namespace OMA.AsynchronousPrimeShifts

open OMA.PrimeShiftLimit (shiftSum two_adic_odd_part)
open OMA.SynchronizedPrimeShifts (chain_size)

private lemma factor_count_prime_prod {ι : Type*} (I : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ I, (p i).Prime) : Ω (∏ i ∈ I, p i) = I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hiP := hp i (mem_insert_self i I)
    have hIP : ∀ j ∈ I, (p j).Prime := fun j hj => hp j (mem_insert_of_mem hj)
    rw [prod_insert hi, ArithmeticFunction.cardFactors_mul hiP.ne_zero
        (Finset.prod_ne_zero_iff.mpr fun j hj => (hIP j hj).ne_zero),
      ArithmeticFunction.cardFactors_apply_prime hiP, ih hIP, card_insert_of_notMem hi]
    omega

/-- Every small terminal uses one of the prime factors, with multiplicity,
of the ratio between the full base layer and the fixed cofactor. -/
theorem small_terminal_count {ι : Type*} (I : Finset ι) {D b ℓ : ℕ} (hD : Odd D)
    (ho : Odd ℓ) (hlarge : D * (2^b+1)^I.card < ℓ.minFac)
    (p : ι → ℕ) (hp : ∀ i ∈ I, (p i).Prime) (hop : ∀ i ∈ I, Odd (p i))
    (hbal : D * ∏ i ∈ I, p i = 2^(b*ℓ)+1) :
    (I.filter fun i => p i ≤ 2^b+1).card = Ω ((2^b+1)/D) := by
  let S := I.filter fun i => p i ≤ 2 ^ b + 1
  have h := small_terminal_product_for_rough_multiplier I hD ho hlarge p hp hop hbal
  change D * (∏ i ∈ S, p i) = 2 ^ b + 1 at h
  have hquot : (2^b+1)/D = ∏ i ∈ S, p i := by
    rw [← h, Nat.mul_div_cancel_left _ hD.pos]
  rw [hquot]
  exact (factor_count_prime_prod S p fun i hi => hp i (mem_filter.mp hi).1).symm

/-- Independent schedules with fixed starting primes and fixed exponent cofactor and an odd multiplier. Finiteness follows if the small endpoints leave at most one large
endpoint. It also follows with at most two large endpoints when the fixed
exponent is neither dyadic nor dyadic times an odd prime of allowed valuation. A high odd-factor multiplicity of the fixed
exponent independently excludes any number of endpoints below its bound. -/
theorem arbitrary_clocks_fixed_cofactor {ι : Type*} (I : Finset ι)
    (start : ι → ℕ) (D s t b : ℕ) (hD : Odd D) (hb : 0 < b)
    (hcount : I.card ≤ Ω ((2^b+1)/D) + Ω (ordCompl[2] b) ∨
      I.card ≤ Ω ((2^b+1)/D) + 1 ∨
      (I.card ≤ Ω ((2^b+1)/D) + 2 ∧
        ¬ (∃ u : ℕ, b = 2^u) ∧
        ¬ (∃ u q : ℕ, q.Prime ∧ Odd q ∧ u ≠ 1 ∧ b = 2^u*q))) :
    ∃ K, ∀ (p j : ι → ℕ → ℕ) (L : ι → ℕ) (ℓ : ℕ), Odd ℓ →
      (∀ i ∈ I, p i 0 = start i) →
      (∀ i ∈ I, ∀ n ≤ L i, (p i n).Prime ∧ 2 < p i n) →
      (∀ i ∈ I, ∀ n < L i, 0 < j i n ∧ p i (n+1) + 1 = 2^(j i n) * p i n) →
      2^(s + ∑ i ∈ I, shiftSum (j i) (L i)) * (2^(b*ℓ)+1) =
        2^(t + b*ℓ) * (D * ∏ i ∈ I, p i (L i)) → ℓ.minFac ≤ K := by
  classical
  let B := 2^b+1
  let C := max (D * B ^ I.card) B
  let K₀ (i : ι) := Classical.choose
    (absorb_bounded_chain (start i) D s t (I.card*b) (B^I.card) hD)
  refine ⟨max C (max b (I.sup K₀)), ?_⟩
  intro p j L ℓ ho hstart hpr hstep hbal
  by_cases hlC : ℓ.minFac ≤ C
  · exact hlC.trans (le_max_left ..)
  have hCℓ := lt_of_not_ge hlC
  have hminle : ℓ.minFac ≤ ℓ := Nat.le_of_dvd ho.pos (Nat.minFac_dvd ℓ)
  have hlB : B < ℓ := ((le_max_right _ _).trans_lt hCℓ).trans_le hminle
  have ha := Nat.mul_pos hb ho.pos
  have hma : ℓ.minFac ≤ b*ℓ := hminle.trans (by simpa using Nat.mul_le_mul_right ℓ hb)
  let v (i : ι) := p i (L i)
  let w (i : ι) := shiftSum (j i) (L i)
  have hprv (i : ι) (hi : i ∈ I) : (v i).Prime := (hpr i hi _ le_rfl).1
  have hvOdd (i : ι) (hi : i ∈ I) : Odd (v i) :=
    (hprv i hi).odd_of_ne_two (ne_of_gt (hpr i hi _ le_rfl).2)
  have hseedOdd : Odd (2^(b*ℓ)+1) := (even_two.pow_of_ne_zero ha.ne').add_odd odd_one
  have hprodOdd : Odd (D * ∏ i ∈ I, v i) := hD.mul (odd_finset_prod hvOdd)
  change 2^(s + ∑ i ∈ I, w i) * (2^(b*ℓ)+1) =
    2^(t+b*ℓ) * (D * ∏ i ∈ I, v i) at hbal
  have hclock := congrArg (padicValNat 2) hbal
  rw [two_adic_odd_part hseedOdd, two_adic_odd_part hprodOdd] at hclock
  have hseed : D * ∏ i ∈ I, v i = 2^(b*ℓ)+1 := by
    have h := hbal
    rw [hclock] at h
    exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h).symm
  let S := I.filter (fun i => v i ≤ B)
  let T := I.filter (fun i => ¬ v i ≤ B)
  have hsmallSize : S.card = Ω ((2^b+1)/D) :=
    small_terminal_count I hD ho ((le_max_left _ _).trans_lt hCℓ) v hprv hvOdd hseed
  have hprodSmall : D * ∏ i ∈ S, v i = B :=
    small_terminal_product_for_rough_multiplier I hD ho ((le_max_left _ _).trans_lt hCℓ) v hprv hvOdd hseed
  have hsplit : B * (∏ i ∈ T, v i) = 2^(b*ℓ)+1 := by
    rw [← hprodSmall, mul_assoc, Finset.prod_filter_mul_prod_filter_not]
    exact hseed
  have hST : S.card + T.card = I.card := Finset.card_filter_add_card_filter_not ..
  have hTsub : T ⊆ I := Finset.filter_subset _ _
  have hT : T.card ≤ 1 := by
    rcases hcount with hMult | hOne | ⟨hTwo,hND,hNP⟩
    · have hmin := odd_part_lower_bound_for_large_terminals I hD hb ho hCℓ v hprv hvOdd hseed
      change Ω (ordCompl[2] b) + 1 ≤ (I.filter fun i => B < v i).card at hmin
      have hlarge : Ω (ordCompl[2] b) + 1 ≤ T.card := by
        simpa only [T, not_le] using hmin
      omega
    · omega
    by_contra! h
    have hcard : T.card = 2 := by omega
    obtain ⟨i,k,hik,hTset⟩ := Finset.card_eq_two.mp hcard
    have hi : i ∈ I := hTsub (hTset.symm ▸ mem_insert_self _ _)
    have hk : k ∈ I := hTsub (hTset.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [hTset, Finset.prod_insert (by simpa using hik), Finset.prod_singleton] at hsplit
    have he : 2^(b*ℓ)+1 = v i * v k * (2^b+1) := by rw [← hsplit, mul_comm]
    obtain ⟨u,q,hbq,hqo,hq⟩ :=
      OMA.ExceptionAlgebra.cofactor_odd_part_shape hb hlB (hprv i hi) (hprv k hk) he
    rcases hq with rfl | hq
    · exact hND ⟨u,by simpa using hbq⟩
    · by_cases hu : u = 1
      · have hb2 : b = 2*q := by simpa [hu] using hbq
        have hq3 : 3 ≤ q := by
          have := hq.two_le
          obtain ⟨m,hm⟩ := hqo
          omega
        change 2^b+1 < ℓ at hlB
        rw [hb2] at hlB he
        exact OMA.ExceptionAlgebra.not_twice_composite_factor_shape hqo hq3 ho hlB
          (hprv i hi) (hprv k hk) he
      · exact hNP ⟨u,q,hq,hqo,hu,hbq⟩
  by_cases hT0 : T.card = 0
  · rw [Finset.card_eq_zero.mp hT0, Finset.prod_empty, mul_one] at hsplit
    have hab : b*ℓ ≤ b := by
      by_contra! h
      have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) h
      change 2^b+1 = 2^(b*ℓ)+1 at hsplit
      omega
    exact (hma.trans hab).trans ((le_max_left _ _).trans (le_max_right ..))
  obtain ⟨i,hTi⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
  have hiT : i ∈ T := hTi.symm ▸ mem_singleton_self i
  have hi := hTsub hiT
  have hsumSmall : ∑ k ∈ S, w k ≤ I.card*b := by
    calc
      _ ≤ ∑ _ ∈ S, b := Finset.sum_le_sum (by
        intro k hk
        obtain ⟨hkI,hkB⟩ := mem_filter.mp hk
        have hsize := (chain_size (p k) (j k) (L k) ((hpr k hkI 0 (Nat.zero_le _)).2.le)
          (fun n hn => (hstep k hkI n hn).1) (fun n hn => (hstep k hkI n hn).2)).1
        by_contra! h
        have hpw := Nat.pow_lt_pow_right (by decide : 1 < 2) h
        change 2 ^ w k + 1 ≤ v k at hsize
        dsimp only [B] at hkB
        omega)
      _ = S.card*b := by simp
      _ ≤ I.card*b := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hprodBound : ∏ k ∈ S, v k ≤ B ^ I.card := calc
    _ ≤ ∏ _ ∈ S, B := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun k hk => (mem_filter.mp hk).2)
    _ = B ^ S.card := Finset.prod_const _
    _ ≤ B ^ I.card := Nat.pow_le_pow_right (by dsimp [B]; positivity)
      (card_le_card (filter_subset _ _))
  have hsmallOdd : Odd (∏ k ∈ S, v k) :=
    odd_finset_prod (fun k hk => hvOdd k (mem_filter.mp hk).1)
  have hsum : (∑ k ∈ S, w k) + w i = ∑ k ∈ I, w k := by
    rw [← Finset.sum_singleton (f := w) (a := i), ← hTi, Finset.sum_filter_add_sum_filter_not]
  have hprod : (∏ k ∈ S, v k) * v i = ∏ k ∈ I, v k := by
    rw [← Finset.prod_singleton (f := v) (a := i), ← hTi, Finset.prod_filter_mul_prod_filter_not]
  have hK := Classical.choose_spec
    (absorb_bounded_chain (start i) D s t (I.card*b) (B^I.card) hD)
    (p i) (j i) (L i) (b*ℓ) (∑ k ∈ S, w k) (∏ k ∈ S, v k) (hstart i hi) ha
    hsumSmall hprodBound hsmallOdd (hpr i hi) (hstep i hi) (by
      rw [Nat.add_assoc, ← show w i = shiftSum (j i) (L i) by rfl, hsum, Nat.mul_assoc,
        ← show v i = p i (L i) by rfl, hprod]
      exact hbal)
  exact (hma.trans hK).trans ((Finset.le_sup (f := K₀) hi).trans ((le_max_right _ _).trans (le_max_right ..)))

/-- The least-prime bound makes every family of pairwise coprime multipliers
finite under the same hypotheses, even when the multipliers are composite. -/
theorem pairwise_coprime_multipliers_finite {M : Set ℕ} (hM : M.Pairwise Nat.Coprime)
    (K : ℕ) (hbound : ∀ m ∈ M, m.minFac ≤ K) : M.Finite := by
  have hDel : (M \ {1}).Finite := by
    apply Set.Finite.of_injOn (f := Nat.minFac) (t := Set.Iic K)
    · intro m hm
      exact hbound m hm.1
    · intro m hm n hn he
      by_contra! h
      have hcop := hM hm.1 hn.1 h
      have hprime := Nat.minFac_prime (show m ≠ 1 from hm.2)
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd m) (he ▸ Nat.minFac_dvd n)
      rw [hcop.gcd_eq_one] at hdiv
      exact hprime.ne_one (Nat.dvd_one.mp hdiv)
    · exact Set.finite_Iic K
  have hall := hDel.union (Set.finite_singleton (1 : ℕ))
  apply hall.subset
  intro m hm
  by_cases h : m = 1
  · exact Or.inr h
  · exact Or.inl ⟨hm,h⟩

/-- For independent clocks, arbitrary composite multipliers are allowed in a
pairwise coprime family. The fixed cofactor and the number of clocks determine
how many endpoints can escape and whether the family is finite. -/
theorem pairwise_coprime_chain_multipliers_finite {ι : Type*} (I : Finset ι)
    (start : ι → ℕ) (D s t b : ℕ) (hD : Odd D) (hb : 0 < b)
    (hcount : I.card ≤ Ω ((2^b+1)/D) + Ω (ordCompl[2] b) ∨
      I.card ≤ Ω ((2^b+1)/D) + 1 ∨
      (I.card ≤ Ω ((2^b+1)/D) + 2 ∧
        ¬ (∃ u : ℕ, b = 2^u) ∧
        ¬ (∃ u q : ℕ, q.Prime ∧ Odd q ∧ u ≠ 1 ∧ b = 2^u*q)))
    {M : Set ℕ} (hM : M.Pairwise Nat.Coprime)
    (hbal : ∀ m ∈ M, Odd m ∧ ∃ (p j : ι → ℕ → ℕ) (L : ι → ℕ),
      (∀ i ∈ I, p i 0 = start i) ∧
      (∀ i ∈ I, ∀ n ≤ L i, (p i n).Prime ∧ 2 < p i n) ∧
      (∀ i ∈ I, ∀ n < L i, 0 < j i n ∧ p i (n+1) + 1 = 2^(j i n) * p i n) ∧
      2^(s + ∑ i ∈ I, shiftSum (j i) (L i)) * (2^(b*m)+1) =
        2^(t + b*m) * (D * ∏ i ∈ I, p i (L i))) :
    M.Finite := by
  obtain ⟨K,hK⟩ := arbitrary_clocks_fixed_cofactor I start D s t b hD hb hcount
  apply pairwise_coprime_multipliers_finite hM K
  intro m hm
  obtain ⟨hodd,p,j,L,hstart,hprime,hstep,heq⟩ := hbal m hm
  exact hK p j L m hodd hstart hprime hstep heq

end OMA.AsynchronousPrimeShifts

#print axioms OMA.AsynchronousPrimeShifts.small_terminal_product_for_rough_multiplier
#print axioms OMA.AsynchronousPrimeShifts.odd_part_lower_bound_for_large_terminals
#print axioms OMA.AsynchronousPrimeShifts.arbitrary_clocks_fixed_cofactor
#print axioms OMA.AsynchronousPrimeShifts.pairwise_coprime_chain_multipliers_finite

namespace OMA.AsynchronousPrimeShifts

open Finset
open scoped ArithmeticFunction.Omega
open OMA.PrimeShiftLimit (shiftSum two_adic_odd_part)
open OMA.SynchronizedPrimeShifts (chain_size)

/-- After absorbing the small endpoints, a fixed odd numerator coefficient
cancels exactly and the surviving endpoints form the primitive seed quotient. -/
theorem weighted_terminal_split {ι : Type*} (I : Finset ι) {A D b m : ℕ}
    (hA : Odd A) (hD : Odd D) (hm : Odd m)
    (p : ι → ℕ) (hp : ∀ i ∈ I, (p i).Prime) (ho : ∀ i ∈ I, Odd (p i))
    (hrough : D * (max A (2^b+1))^I.card < m.minFac)
    (hbal : D * ∏ i ∈ I, p i = A * (2^(b*m)+1)) :
    let B := 2^b+1
    let S := I.filter (fun i => p i ≤ max A B)
    let T := I.filter (fun i => ¬ p i ≤ max A B)
    D * (∏ i ∈ S, p i) = A * B ∧ B * (∏ i ∈ T, p i) = 2^(b*m)+1 ∧
      S.card = Ω (A*B/D) := by
  dsimp only
  let B : ℕ := 2^b+1
  let H := max A B
  let S := I.filter (fun i => p i ≤ H)
  let T := I.filter (fun i => ¬ p i ≤ H)
  let C := D * ∏ i ∈ S, p i
  have hsplit : C * (∏ i ∈ T, p i) = A * (2^(b*m)+1) := by
    change D * (∏ i ∈ S, p i) * (∏ i ∈ T, p i) = _
    rw [mul_assoc, Finset.prod_filter_mul_prod_filter_not]
    exact hbal
  have hcop (x : ℕ) (hpos : 0 < x) (hx : x ≤ H) : x.Coprime (∏ i ∈ T, p i) := by
    apply Nat.coprime_of_dvd
    intro q hq hqx hqT
    obtain ⟨i,hi,hqi⟩ := (hq.prime.dvd_finsetProd_iff p).mp hqT
    have hqi' := (Nat.prime_dvd_prime_iff_eq hq (hp i (mem_filter.mp hi).1)).mp hqi
    exact (mem_filter.mp hi).2 (hqi' ▸ (Nat.le_of_dvd hpos hqx).trans hx)
  obtain ⟨d,hd⟩ := (hcop A hA.pos (le_max_left ..)).dvd_of_dvd_mul_right
    (show A ∣ C * (∏ i ∈ T, p i) by rw [hsplit]; exact dvd_mul_right ..)
  have hC : Odd C := hD.mul (odd_finset_prod fun i hi => ho i (mem_filter.mp hi).1)
  have hdo : Odd d := (Nat.odd_mul.mp (hd ▸ hC)).2
  have hbalance : d * (∏ i ∈ T, p i) = 2^(b*m)+1 := by
    rw [hd, mul_assoc] at hsplit
    exact Nat.eq_of_mul_eq_mul_left hA.pos hsplit
  have hCbound : C ≤ D * H^I.card := Nat.mul_le_mul_left _ (calc
    _ ≤ ∏ _ ∈ S, H := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun i hi => (mem_filter.mp hi).2)
    _ = H ^ S.card := Finset.prod_const _
    _ ≤ H ^ I.card := Nat.pow_le_pow_right ((Nat.zero_lt_succ _).trans_le (le_max_right ..))
      (Finset.card_le_card (Finset.filter_subset _ _)))
  have hdle : d ≤ C := Nat.le_of_dvd hC.pos ⟨A, by simpa [mul_comm] using hd⟩
  have hdrough : d < m.minFac := (hdle.trans hCbound).trans_lt hrough
  have hdB : d ∣ B := odd_modulus_dvd_base_layer hdo hm hdrough ⟨_, hbalance.symm⟩
  have hBpos : 0 < B := Nat.zero_lt_succ _
  have hBd : B ∣ d := by
    apply (hcop B hBpos (le_max_right ..)).dvd_of_dvd_mul_right
    rw [hbalance, pow_mul]
    simpa [B] using hm.nat_add_dvd_pow_add_pow (x := 2^b) (y := 1)
  have hEq := Nat.dvd_antisymm hdB hBd
  subst d
  have hquot : A*B/D = ∏ i ∈ S, p i := by
    rw [← hd]
    exact Nat.mul_div_cancel_left _ hD.pos
  change C = A*B ∧ B * (∏ i ∈ T, p i) = 2^(b*m)+1 ∧ S.card = Ω (A*B/D)
  rw [hquot]
  exact ⟨hd,hbalance,(factor_count_prime_prod S p
    fun i hi => hp i (mem_filter.mp hi).1).symm⟩

/-- The independent-chain finiteness criterion with arbitrary fixed odd
coefficients. The small endpoints are removed before the one-chain or
cyclotomic criterion is applied to the survivors. -/
theorem weighted_arbitrary_clocks_fixed_cofactor {ι : Type*} (I : Finset ι)
    (start : ι → ℕ) (A D s t b : ℕ) (hA : Odd A) (hD : Odd D) (hb : 0 < b)
    (hcount : I.card ≤ Ω (A*(2^b+1)/D) + Ω (ordCompl[2] b) ∨
      I.card ≤ Ω (A*(2^b+1)/D) + 1 ∨
      (I.card ≤ Ω (A*(2^b+1)/D) + 2 ∧
        ¬ (∃ u : ℕ, b = 2^u) ∧
        ¬ (∃ u q : ℕ, q.Prime ∧ Odd q ∧ u ≠ 1 ∧ b = 2^u*q))) :
    ∃ K, ∀ (p j : ι → ℕ → ℕ) (L : ι → ℕ) (m : ℕ), Odd m →
      (∀ i ∈ I, p i 0 = start i) →
      (∀ i ∈ I, ∀ n ≤ L i, (p i n).Prime ∧ 2 < p i n) →
      (∀ i ∈ I, ∀ n < L i, 0 < j i n ∧ p i (n+1)+1 = 2^(j i n)*p i n) →
      2^(s + ∑ i ∈ I, shiftSum (j i) (L i)) * (A * (2^(b*m)+1)) =
        2^(t + b*m) * (D * ∏ i ∈ I, p i (L i)) → m.minFac ≤ K := by
  classical
  let B : ℕ := 2^b+1
  let H := max A B
  let U := I.powerset.product (range (I.card*H+1))
  let admissible (T : Finset ι) : Prop :=
    T.card ≤ Ω (ordCompl[2] b) ∨ T.card ≤ 1 ∨
      (T.card ≤ 2 ∧ ¬ (∃ u : ℕ, b = 2^u) ∧
        ¬ (∃ u q : ℕ, q.Prime ∧ Odd q ∧ u ≠ 1 ∧ b = 2^u*q))
  have hB : Odd B := (even_two.pow_of_ne_zero hb.ne').add_odd odd_one
  have hzero : Ω ((2^b+1)/B) = 0 := by simp [B]
  have bound (T : Finset ι) (r : ℕ) (hT : admissible T) :=
    arbitrary_clocks_fixed_cofactor T start B (s+r) t b hB hb (by
      rw [hzero]
      simpa only [zero_add] using hT)
  let f (v : Finset ι × ℕ) :=
    if ok : admissible v.1 then Classical.choose (bound v.1 v.2 ok) else 0
  refine ⟨max (D*H^I.card) (U.sup f), ?_⟩
  intro p j L m hm hstart hpr hstep hbal
  by_cases hsmall : m.minFac ≤ D*H^I.card
  · exact hsmall.trans (le_max_left ..)
  let v (i : ι) := p i (L i)
  let w (i : ι) := shiftSum (j i) (L i)
  have hprv (i : ι) (hi : i ∈ I) : (v i).Prime := (hpr i hi _ le_rfl).1
  have hov (i : ι) (hi : i ∈ I) : Odd (v i) :=
    (hprv i hi).odd_of_ne_two (ne_of_gt (hpr i hi _ le_rfl).2)
  have hseedOdd : Odd (A*(2^(b*m)+1)) :=
    hA.mul ((even_two.pow_of_ne_zero (Nat.mul_pos hb hm.pos).ne').add_odd odd_one)
  have hprodOdd := hD.mul (odd_finset_prod hov)
  change 2^(s + ∑ i ∈ I, w i) * (A*(2^(b*m)+1)) =
    2^(t+b*m) * (D * ∏ i ∈ I, v i) at hbal
  have hclock := congrArg (padicValNat 2) hbal
  rw [two_adic_odd_part hseedOdd, two_adic_odd_part hprodOdd] at hclock
  have hseed : D * ∏ i ∈ I, v i = A*(2^(b*m)+1) := by
    have h := hbal
    rw [hclock] at h
    exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h).symm
  let S := I.filter (fun i => v i ≤ H)
  let T := I.filter (fun i => ¬ v i ≤ H)
  obtain ⟨_,hlarge,hScard⟩ := weighted_terminal_split I hA hD hm v hprv hov
    (lt_of_not_ge hsmall) hseed
  have hST : S.card + T.card = I.card := Finset.card_filter_add_card_filter_not ..
  have hS : S.card = Ω (A*(2^b+1)/D) := hScard
  have hT : admissible T := by
    rcases hcount with h | h | ⟨h,hN,hP⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨by omega,hN,hP⟩)
  have hsub : T ⊆ I := Finset.filter_subset _ _
  let r := ∑ i ∈ S, w i
  have hr : r ≤ I.card*H := calc
    r ≤ ∑ _ ∈ S, H := Finset.sum_le_sum (by
      intro i hi
      obtain ⟨hiI,hiH⟩ := mem_filter.mp hi
      have hL := (chain_size (p i) (j i) (L i) (hpr i hiI 0 (Nat.zero_le _)).2.le
        (fun n hn => (hstep i hiI n hn).1) (fun n hn => (hstep i hiI n hn).2)).1
      change 2^w i + 1 ≤ v i at hL
      have hw := Nat.lt_two_pow_self (n := w i)
      omega)
    _ = S.card*H := by simp
    _ ≤ I.card*H := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hnew : 2^(s + r + ∑ i ∈ T, w i) * (2^(b*m)+1) =
      2^(t+b*m) * (B * ∏ i ∈ T, v i) := by
    rw [Nat.add_assoc, show r + (∑ i ∈ T, w i) = ∑ i ∈ I, w i by
      exact Finset.sum_filter_add_sum_filter_not .., hclock]
    congr 1
    exact hlarge.symm
  have hle : m.minFac ≤ f (T,r) := by
    simp only [f, dif_pos hT]
    exact Classical.choose_spec (bound T r hT) p j L m hm
      (fun i hi => hstart i (hsub hi))
      (fun i hi => hpr i (hsub hi))
      (fun i hi => hstep i (hsub hi)) hnew
  have hmem : (T,r) ∈ U := Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr hsub,Finset.mem_range.mpr (Nat.lt_succ_of_le hr)⟩
  exact hle.trans ((Finset.le_sup (f := f) hmem).trans (le_max_right ..))

end OMA.AsynchronousPrimeShifts

#print axioms OMA.AsynchronousPrimeShifts.weighted_terminal_split
#print axioms OMA.AsynchronousPrimeShifts.weighted_arbitrary_clocks_fixed_cofactor

namespace OMA.AsynchronousPrimeShifts

open Finset
open scoped ArithmeticFunction.Omega
open OMA.PrimeShiftLimit (shiftSum)

/-- Independent weighted balances admit only finitely many pairwise
coprime odd multipliers under the endpoint-count criterion. -/
theorem weighted_coprime_chain_multipliers_finite {ι : Type*} (I : Finset ι)
    (start : ι → ℕ) (A D s t b : ℕ) (hA : Odd A) (hD : Odd D) (hb : 0 < b)
    (hcount : I.card ≤ Ω (A*(2^b+1)/D) + Ω (ordCompl[2] b) ∨
      I.card ≤ Ω (A*(2^b+1)/D) + 1 ∨
      (I.card ≤ Ω (A*(2^b+1)/D) + 2 ∧
        ¬ (∃ u : ℕ, b = 2^u) ∧
        ¬ (∃ u q : ℕ, q.Prime ∧ Odd q ∧ u ≠ 1 ∧ b = 2^u*q)))
    {M : Set ℕ} (hM : M.Pairwise Nat.Coprime)
    (hbal : ∀ m ∈ M, Odd m ∧ ∃ (p j : ι → ℕ → ℕ) (L : ι → ℕ),
      (∀ i ∈ I, p i 0 = start i) ∧
      (∀ i ∈ I, ∀ n ≤ L i, (p i n).Prime ∧ 2 < p i n) ∧
      (∀ i ∈ I, ∀ n < L i, 0 < j i n ∧ p i (n+1) + 1 = 2^(j i n) * p i n) ∧
      2^(s + ∑ i ∈ I, shiftSum (j i) (L i)) * (A * (2^(b*m)+1)) =
        2^(t + b*m) * (D * ∏ i ∈ I, p i (L i))) :
    M.Finite := by
  obtain ⟨K,hK⟩ := weighted_arbitrary_clocks_fixed_cofactor I start A D s t b hA hD hb hcount
  apply pairwise_coprime_multipliers_finite hM K
  intro m hm
  obtain ⟨ho,p,j,L,hstart,hprime,hstep,heq⟩ := hbal m hm
  exact hK p j L m ho hstart hprime hstep heq

end OMA.AsynchronousPrimeShifts

#print axioms OMA.AsynchronousPrimeShifts.weighted_coprime_chain_multipliers_finite
