import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3

/-! The total binary exponent bounds the number of Mersenne terminal primes. -/

open Finset

namespace OMA.MersenneTerminalCount

lemma sum_distinct_from (E : Finset ℕ) (l : ℕ) (h : ∀ e ∈ E, l ≤ e) :
    E.card * (E.card + 2 * l) ≤ 2 * (∑ e ∈ E, e) + E.card := by
  induction E using Finset.strongInductionOn generalizing l with
  | _ E ih =>
    by_cases hE : E.Nonempty
    · let x := E.min' hE
      have hx : x ∈ E := E.min'_mem hE
      have hl : l ≤ x := h x hx
      have hrest : ∀ y ∈ E.erase x, l + 1 ≤ y := by
        intro y hy
        have hxy : x ≤ y := E.min'_le y (mem_of_mem_erase hy)
        have hne := ne_of_mem_erase hy
        omega
      have hsmall := ih (E.erase x) (erase_ssubset hx) (l + 1) hrest
      have hcard : (E.erase x).card + 1 = E.card := by
        rw [card_erase_of_mem hx, Nat.sub_add_cancel (card_pos.mpr hE)]
      have hsum := Finset.sum_erase_add E (fun e : ℕ => e) hx
      rw [← hcard, ← hsum]
      nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hE]

lemma oddProduct (T : Finset ℕ) (hodd : ∀ p ∈ T, Odd p) : Odd (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp]
    exact (hodd p (mem_insert_self _ _)).mul (ih (fun q hq => hodd q (mem_insert_of_mem hq)))

end OMA.MersenneTerminalCount

open OMA.MersenneTerminalCount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H1 := by
  intro D k a T hD ha hT hbal
  dsimp
  let M := T.filter (fun p => ordCompl[2] (1 + p) = 1)
  let v (p : ℕ) := (1 + p).factorization 2
  have hv (p : ℕ) (hp : p ∈ M) : 2 ^ v p = 1 + p := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [(mem_filter.mp hp).2, mul_one] at h
    exact h
  have hvTwo (p : ℕ) (hp : p ∈ M) : 2 ≤ v p := by
    have hp' := hT p (mem_filter.mp hp).1
    have hlarge := hp'.1.two_le
    have he := hv p hp
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show v p ≤ 1 by omega)
    simp only [pow_one] at hle
    omega
  have hinj : Set.InjOn v (M : Set ℕ) := by
    intro p hp q hq heq
    have h := hv p hp
    rw [heq, hv q hq] at h
    omega
  have htri := sum_distinct_from (M.image v) 2 (fun e he => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact hvTwo p hp)
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at htri
  have hdvd : 2 ^ (∑ p ∈ M, v p) ∣ ∏ p ∈ T, (1 + p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    have heq : (∏ p ∈ M, 2 ^ v p) = ∏ p ∈ M, (1 + p) :=
      Finset.prod_congr rfl hv
    rw [heq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hodd (p : ℕ) (hp : p ∈ T) : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have hb : Odd (D * ∏ p ∈ T, p) := hD.mul (oddProduct T hodd)
  have hd := (hdvd.mul_left (2 ^ a + 1))
  rw [hbal, mul_assoc] at hd
  have hbudget : (∑ p ∈ M, v p) ≤ a + 1 - k := by
    by_contra! hn
    have he := (pow_dvd_pow 2 (show a + 1 - k + 1 ≤ ∑ p ∈ M, v p by omega)).trans hd
    rw [pow_succ] at he
    exact hb.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) he)
  change M.card * (M.card + 3) ≤ _
  nlinarith
