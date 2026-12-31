module

public import Solution.Defs

@[expose] public section

open Filter
open scoped Topology

namespace Erdos859
section DensityBoundsProof

/-! ### Section 1: Periodic sets and exact natural density -/

/-- A set `S : Set ℕ` that is periodic on positive integers with period `M > 0` has exact
natural density `((Finset.Icc 1 M).filter (· ∈ S)).card / M`. -/
private lemma hasDensity_of_periodic {S : Set ℕ} [DecidablePred (· ∈ S)] {M : ℕ} (hM : 0 < M)
    (hper : ∀ n, 1 ≤ n → (n ∈ S ↔ n + M ∈ S)) :
    S.HasDensity ((((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / M) := by
  have hper_mul : ∀ k n, 1 ≤ n → (n ∈ S ↔ n + k * M ∈ S) := by
    intro k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      have h1 := ih n hn
      have h2 := hper (n + k * M) (by omega)
      simpa [Nat.succ_mul, Nat.add_assoc] using h1.trans h2
  set c := ((Finset.Icc 1 M).filter (· ∈ S)).card
  have hblock : ∀ k, ((Finset.Icc (k * M + 1) ((k + 1) * M)).filter (· ∈ S)).card = c := by
    intro k
    refine Finset.card_bij (fun x _ => x - k * M) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      have hle_M : x - k * M ≤ M := by
        have h1 : (k + 1) * M = k * M + M := by ring
        omega
      refine ⟨⟨by omega, hle_M⟩, ?_⟩
      have hsub : x - k * M + k * M = x := by omega
      exact (hper_mul k (x - k * M) (by omega)).mpr (by rw [hsub]; exact hx.2)
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy
      refine ⟨y + k * M, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by nlinarith⟩, (hper_mul k y hy.1.1).mp hy.2⟩
  have hsum_blocks : ∀ q, ((Finset.Icc 1 (q * M)).filter (· ∈ S)).card = q * c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.Icc 1 ((q + 1) * M) =
          Finset.Icc 1 (q * M) ∪ Finset.Icc (q * M + 1) ((q + 1) * M) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        constructor
        · intro hx; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
      have hdisj : Disjoint (Finset.Icc 1 (q * M)) (Finset.Icc (q * M + 1) ((q + 1) * M)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hblock q]
      ring
  have hncard_eq : ∀ b : ℕ, ((S ∩ Set.univ) ∩ Set.Iio b).ncard =
      ((Finset.range b).filter (· ∈ S)).card := by
    intro b
    have hset : (S ∩ Set.univ) ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ S)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_range]
      tauto
    rw [hset, Set.ncard_coe_finset]
  have hden_eq : ∀ b : ℕ, (Set.univ ∩ Set.Iio b).ncard = b := by
    intro b
    have hset : (Set.univ : Set ℕ) ∩ Set.Iio b = ↑(Finset.range b) := by
      ext x; simp [Set.mem_Iio]
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  have hcard_bounds : ∀ b : ℕ, 1 ≤ b →
      (b / M) * c ≤ ((Finset.range b).filter (· ∈ S)).card + M ∧
      ((Finset.range b).filter (· ∈ S)).card ≤ (b / M) * c + M + 1 := by
    intro b hb
    set q := b / M
    have hq_le : q * M ≤ b := Nat.div_mul_le_self b M
    have hb_lt : b < q * M + M := Nat.lt_div_mul_add hM (a := b)
    have hsub1 : (Finset.Icc 1 (q * M)).filter (· ∈ S) ⊆
        (Finset.range b).filter (· ∈ S) ∪ Finset.Icc b (q * M) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_range] at hx ⊢
      by_cases hxb : x < b
      · exact Or.inl ⟨hxb, hx.2⟩
      · exact Or.inr ⟨by omega, hx.1.2⟩
    have hcard_tail1 : (Finset.Icc b (q * M)).card ≤ 1 := by
      rw [Nat.card_Icc]; omega
    have hlow : q * c ≤ ((Finset.range b).filter (· ∈ S)).card + 1 := by
      rw [← hsum_blocks q]
      calc ((Finset.Icc 1 (q * M)).filter (· ∈ S)).card
          ≤ ((Finset.range b).filter (· ∈ S) ∪ Finset.Icc b (q * M)).card :=
            Finset.card_le_card hsub1
        _ ≤ ((Finset.range b).filter (· ∈ S)).card + (Finset.Icc b (q * M)).card :=
            Finset.card_union_le _ _
        _ ≤ ((Finset.range b).filter (· ∈ S)).card + 1 := by omega
    have hsub2 : (Finset.range b).filter (· ∈ S) ⊆
        (Finset.Icc 1 (q * M)).filter (· ∈ S) ∪ ({0} ∪ Finset.Icc (q * M + 1) (b - 1)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_singleton] at hx ⊢
      by_cases hx0 : x = 0
      · exact Or.inr (Or.inl hx0)
      · by_cases hxq : x ≤ q * M
        · exact Or.inl ⟨⟨by omega, hxq⟩, hx.2⟩
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    have hcard_tail2 : (Finset.Icc (q * M + 1) (b - 1)).card ≤ M := by
      rw [Nat.card_Icc]; omega
    have hhigh : ((Finset.range b).filter (· ∈ S)).card ≤ q * c + M + 1 := by
      calc ((Finset.range b).filter (· ∈ S)).card
          ≤ ((Finset.Icc 1 (q * M)).filter (· ∈ S) ∪
              ({0} ∪ Finset.Icc (q * M + 1) (b - 1))).card := Finset.card_le_card hsub2
        _ ≤ ((Finset.Icc 1 (q * M)).filter (· ∈ S)).card +
              ({0} ∪ Finset.Icc (q * M + 1) (b - 1)).card := Finset.card_union_le _ _
        _ ≤ q * c + (({0} : Finset ℕ).card + (Finset.Icc (q * M + 1) (b - 1)).card) := by
            rw [hsum_blocks q]
            exact Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ q * c + M + 1 := by simp only [Finset.card_singleton]; omega
    exact ⟨by omega, hhigh⟩
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (M : ℝ) + 2) / ε)
  refine ⟨max N 1, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hbN : N ≤ b := le_trans (le_max_left _ _) hb
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [Set.partialDensity, hncard_eq, hden_eq, Real.dist_eq]
  obtain ⟨hlow, hhigh⟩ := hcard_bounds b hb1
  set q := b / M
  set k := ((Finset.range b).filter (· ∈ S)).card
  have hc_le : (c : ℝ) ≤ M := by
    have : c ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : c ≤ M)
  have hqM_le : (q : ℝ) * M ≤ b := by exact_mod_cast Nat.div_mul_le_self b M
  have hb_lt_qM : (b : ℝ) < (q : ℝ) * M + M := by
    exact_mod_cast Nat.lt_div_mul_add hM (a := b)
  have hlowR : (q : ℝ) * c ≤ (k : ℝ) + M := by exact_mod_cast hlow
  have hhighR : (k : ℝ) ≤ (q : ℝ) * c + M + 1 := by exact_mod_cast hhigh
  have habs : |(k : ℝ) / b - (c : ℝ) / M| ≤ (2 * (M : ℝ) + 2) / b := by
    rw [abs_le]
    have h1 : (q : ℝ) * c / b ≤ (c : ℝ) / M := by
      rw [div_le_div_iff₀ hb_pos hM_pos]
      nlinarith
    have h2 : (c : ℝ) / M - (q : ℝ) * c / b ≤ (M : ℝ) / b := by
      rw [div_sub_div _ _ hM_pos.ne' hb_pos.ne', div_le_div_iff₀ (mul_pos hM_pos hb_pos) hb_pos]
      have hcb : (c : ℝ) * ((b : ℝ) - (q : ℝ) * M) ≤ (M : ℝ) * M := by nlinarith
      nlinarith
    have h2M : ((M : ℝ) + (M : ℝ)) / b ≤ (2 * (M : ℝ) + 2) / b :=
      div_le_div_of_nonneg_right (by linarith) hb_pos.le
    have hM1 : ((M : ℝ) + 1) / b ≤ (2 * (M : ℝ) + 2) / b :=
      div_le_div_of_nonneg_right (by linarith) hb_pos.le
    constructor
    · have hk_ge : (q : ℝ) * c / b - (M : ℝ) / b ≤ (k : ℝ) / b := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hb_pos.le
      rw [add_div] at h2M
      linarith
    · have hk_le : (k : ℝ) / b ≤ (q : ℝ) * c / b + ((M : ℝ) + 1) / b := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hb_pos.le
      linarith
  have hlt : (2 * (M : ℝ) + 2) / b < ε := by
    rw [div_lt_iff₀ hb_pos]
    have hN_lt : (2 * (M : ℝ) + 2) / ε < b := lt_of_lt_of_le hN (by exact_mod_cast hbN)
    rw [div_lt_iff₀ hε] at hN_lt
    linarith
  exact lt_of_le_of_lt habs hlt

/-- `DivisorSumSet t` is periodic on positive integers for any modulus `M > 0` divisible by
every `d ∈ [1, t]`. -/
private lemma divisorSumSet_periodic {t M : ℕ} (hM : 0 < M)
    (hdvd : ∀ d, 1 ≤ d → d ≤ t → d ∣ M) :
    ∀ n, 1 ≤ n → (n ∈ DivisorSumSet t ↔ n + M ∈ DivisorSumSet t) := by
  intro n hn
  have hiff : ∀ d, 1 ≤ d → d ≤ t → (d ∈ Nat.divisors n ↔ d ∈ Nat.divisors (n + M)) := by
    intro d hd1 hdt
    simp only [Nat.mem_divisors]
    have hdM : d ∣ M := hdvd d hd1 hdt
    constructor
    · rintro ⟨hdn, _⟩
      exact ⟨dvd_add hdn hdM, by omega⟩
    · rintro ⟨hdnM, _⟩
      exact ⟨(Nat.dvd_add_left hdM).mp hdnM, by omega⟩
  constructor
  · rintro ⟨s, hs, ht⟩
    refine ⟨s, ?_, ht⟩
    intro d hd
    have hd_div := hs hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
    have hdt : d ≤ t := by
      rw [ht]; exact Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hd
    exact (hiff d hd1 hdt).mp hd_div
  · rintro ⟨s, hs, ht⟩
    refine ⟨s, ?_, ht⟩
    intro d hd
    have hd_div := hs hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
    have hdt : d ≤ t := by
      rw [ht]; exact Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hd
    exact (hiff d hd1 hdt).mpr hd_div

/-! ### Section 2: Elementary Mertens bounds (First and Second Theorems) -/

private lemma log_factorial_eq_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih]
    rw [Finset.sum_Icc_succ_top (by omega), add_comm]

private lemma log_factorial_ge (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    cases m with
    | zero => simp
    | succ k =>
      have hm_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hstep : ((k + 1 : ℕ) : ℝ) *
          (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k + 2 : ℕ)) hm_pos)
        have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [h2] at h1
        have := mul_le_mul_of_nonneg_left h1 hm_pos.le
        rwa [mul_one_div_cancel hm_pos.ne'] at this
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast2]
      have hlin : ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) + Real.log ((k + 2 : ℕ) : ℝ) -
            ((k + 1 : ℕ) : ℝ) - 1 := by rw [hcast]; ring
      linarith

/-- Elementary tail bound: `∑_{k=2}^n (log k) / (k (k - 1)) ≤ 8`. -/
private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsq1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hsq1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    -- log k = 2 log(√k) ≤ 2 (√k - 1) ≤ 2 √k
    have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have h1 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        rw [Real.log_sqrt hk_pos.le]; ring
      have h2 := Real.log_le_sub_one_of_pos hsq_pos
      linarith
    -- 1/√(k-1) - 1/√k ≥ 1 / (2 k √k)
    have hdiff_ge : 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) ≤
        1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) := by
      have hprod_eq : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
        have hsqk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
        have hsqk1 : Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
        nlinarith
      have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        linarith
      have hdenom_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
        have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          calc Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)
              ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := by gcongr
            _ = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        have hpos : 0 ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) := by positivity
        nlinarith
      have hdiff_eq : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
        rw [div_sub_div _ _ hsq1_pos.ne' hsq_pos.ne']
        field_simp
        nlinarith
      rw [hdiff_eq]
      exact one_div_le_one_div_of_le (by positivity) hdenom_le
    -- log k / (k (k - 1)) ≤ 4 / (k √k) ≤ 8 (1/√(k-1) - 1/√k)
    have hmain : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      have h1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
      have h2 : Real.log (k : ℝ) * Real.sqrt (k : ℝ) ≤ 2 * (k : ℝ) := by
        calc Real.log (k : ℝ) * Real.sqrt (k : ℝ)
            ≤ (2 * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) := by gcongr
          _ = 2 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
          _ = 2 * (k : ℝ) := by rw [Real.mul_self_sqrt hk_pos.le]
      nlinarith
    calc Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
        ≤ 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := hmain
      _ = 8 * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))) := by ring
      _ ≤ 8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by gcongr
  calc ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 2 n, 8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 8 * ∑ k ∈ Finset.Icc 2 n, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 8 * 1 := by
        gcongr
        clear hterm
        induction n with
        | zero => simp
        | succ m ih =>
          by_cases hm : m < 2
          · interval_cases m <;> simp
          · push Not at hm
            rw [Finset.sum_Icc_succ_top (by omega)]
            -- Prove telescoping directly by induction: sum ≤ 1 - 1/√n
            have htele : ∀ r, 1 ≤ r →
                ∑ k ∈ Finset.Icc 2 r, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
                  1 - 1 / Real.sqrt (r : ℝ) := by
              intro r hr
              induction r with
              | zero => omega
              | succ s ihs =>
                by_cases hs : s = 0
                · subst hs; simp
                · rw [Finset.sum_Icc_succ_top (by omega), ihs (by omega)]
                  simp only [Nat.add_sub_cancel]
                  ring
            rw [← Finset.sum_Icc_succ_top (by omega), htele (m + 1) (by omega)]
            have : 0 ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
            linarith
    _ = 8 := by ring

/-- `∑_{p ≤ n} (log p) / p = log n + O(1)` with explicit constant `12`. -/
private lemma mertens_first_bound (n : ℕ) (hn : 2 ≤ n) :
    |(∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / p) - Real.log (n : ℝ)| ≤ 12 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_fact_le : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    rw [log_factorial_eq_sum]
    calc ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          exact Real.log_le_log (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
      _ = (n : ℝ) * Real.log n := by simp [Nat.card_Icc]
  have hlog_fact_ge := log_factorial_ge n
  have hfact_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  -- Legendre's formula in terms of Nat.factorization
  have hlog_fact_padic : Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) := by
    have hprod : n.factorial = ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hfact_ne
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h.symm
    have hsub : n.factorial.primeFactors ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hle : p ≤ n := (hp'.dvd_factorial).mp hdvd
      simp [Finset.mem_Icc, hp', hle, hp'.one_le]
    have hprod2 : n.factorial =
        ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n.factorial.factorization p) := by
      conv_lhs => rw [hprod]
      refine Finset.prod_subset hsub fun p _ hnot => ?_
      have h0 : n.factorial.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hnot
      simp [h0]
    conv_lhs => rw [hprod2]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp'.ne_zero)
  -- For each prime p ≤ n: n / p ≤ factorization p n! ≤ n / p + n / (p (p - 1))
  have hfac_eq : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i := by
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hp'⟩
    rw [Nat.factorization_def _ hp']
    exact multiplicity_factorial (Nat.lt_succ_self (Nat.log p n))
  have hfac_ge : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (n : ℝ) / p - 1 ≤ (n.factorial.factorization p : ℝ) := by
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hle : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    rw [hfac_eq p hp]
    have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
      simp only [Finset.mem_Ico]
      exact ⟨le_rfl, Nat.succ_le_succ (Nat.log_pos hp'.one_lt hle)⟩
    have hdiv : n / p ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i := by
      simpa using Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
    have hdivR : ((n / p : ℕ) : ℝ) ≤ ((∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have hlt : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by
      exact_mod_cast Nat.lt_div_mul_add hp'.pos (a := n)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have : (n : ℝ) / p - 1 < ((n / p : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]; linarith
    linarith
  have hfac_le : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    rw [hfac_eq p hp]
    have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
    calc ((∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i : ℕ) : ℝ)
        = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self n (p ^ i)
      _ = (n : ℝ) * ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 / (p : ℝ)) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [one_div_pow, div_eq_mul_inv, one_div]
      _ ≤ (n : ℝ) * (1 / ((p : ℝ) - 1)) := by
          gcongr
          have hsum_eq : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 / (p : ℝ)) ^ i =
              (1 / (p : ℝ)) * ∑ j ∈ Finset.range (Nat.log p n), (1 / (p : ℝ)) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
            · intro j hj; simp only [Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro i hi; simp only [Finset.mem_Ico] at hi
              rw [← pow_succ', Nat.sub_add_cancel hi.1]
          rw [hsum_eq, geom_sum_eq hr1.ne]
          have h1 : 0 ≤ (1 / (p : ℝ)) ^ Nat.log p n := by positivity
          have h2 : ((1 / (p : ℝ)) ^ Nat.log p n - 1) / (1 / (p : ℝ) - 1) ≤
              1 / (1 - 1 / (p : ℝ)) := by
            rw [show ((1 / (p : ℝ)) ^ Nat.log p n - 1) / (1 / (p : ℝ) - 1) =
                (1 - (1 / (p : ℝ)) ^ Nat.log p n) / (1 - 1 / (p : ℝ)) by
                  rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ) (1 / (p : ℝ)), neg_div_neg_eq]]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
          have h3 : (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) = 1 / ((p : ℝ) - 1) := by
            field_simp
          calc (1 / (p : ℝ)) * (((1 / (p : ℝ)) ^ Nat.log p n - 1) / (1 / (p : ℝ) - 1))
              ≤ (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) := by gcongr
            _ = 1 / ((p : ℝ) - 1) := h3
      _ = (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
  -- Chebyshev upper bound: ∑_{p ≤ n} log p = θ(n) ≤ log 4 * n ≤ 2 * n
  have htheta_le : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn_pos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h4, Real.log_mul (by norm_num) (by norm_num)]; linarith
    have heq : Chebyshev.theta (n : ℝ) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
      unfold Chebyshev.theta
      rw [Nat.floor_natCast]
      congr 1
    rw [← heq]
    nlinarith
  -- Tail sum ≤ 8
  have htail : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
    have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, hp.1.2⟩
    calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
          simp only [Finset.mem_Icc] at hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
          exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
      _ ≤ 8 := sum_log_div_mul_pred_le n
  -- Combine upper and lower bounds
  set S := ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / p
  have hS_upper : (n : ℝ) * S - 2 * (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [hlog_fact_padic]
    calc (n : ℝ) * S - 2 * (n : ℝ)
        ≤ (n : ℝ) * S - ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by linarith
      _ = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log (p : ℝ) := by
          simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' : p.Prime := (Finset.mem_filter.mp hp).2
          have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
          exact mul_le_mul_of_nonneg_right (hfac_ge p hp) hlp
  have hS_lower : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * S + 8 * (n : ℝ) := by
    rw [hlog_fact_padic]
    calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' : p.Prime := (Finset.mem_filter.mp hp).2
          have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
          exact mul_le_mul_of_nonneg_right (hfac_le p hp) hlp
      _ = (n : ℝ) * S + (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (n : ℝ) * S + 8 * (n : ℝ) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- Mertens' second theorem (elementary form): `|∑_{p ≤ n} 1/p - log (log n)| ≤ 40` for `n ≥ 3`. -/
private lemma mertens_second_bound (n : ℕ) (hn : 3 ≤ n) :
    |(∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log (n : ℝ))| ≤ 40 := by
  let a : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / k else 0
  let M : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, a j
  have hM_eq : ∀ k, M k = ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) / p := by
    intro k
    simp only [M, a, Finset.sum_filter]
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / p =
      ∑ k ∈ Finset.Icc 2 n, a k / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]
    have h1 : ∑ k ∈ Finset.Icc 1 n, (if k.Prime then (1 : ℝ) / k else 0) =
        ∑ k ∈ Finset.Icc 2 n, (if k.Prime then (1 : ℝ) / k else 0) := by
      have : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
      simp [Nat.not_prime_one]
    rw [h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [a]
    split_ifs with hp
    · have hlk : Real.log (k : ℝ) ≠ 0 := by
        exact ne_of_gt (Real.log_pos (by exact_mod_cast hp.one_lt))
      field_simp
    · simp
  -- Discrete Abel summation:
  -- ∑_{k=2}^n a k / log k = M n / log n + ∑_{k=2}^{n-1} M k * (1/log k - 1/log(k+1))
  have habel : ∀ m, 2 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, a k / Real.log (k : ℝ) =
        M m / Real.log (m : ℝ) +
          ∑ k ∈ Finset.Icc 2 (m - 1), M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r < 2
      · have hr1 : r = 1 := by omega
        subst hr1
        have hM2 : M 2 = a 2 := by
          simp only [M, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2)]
          simp [a, Nat.not_prime_one]
        simp [hM2]
      · push Not at hr
        have hstep : M (r + 1) = M r + a (r + 1) := by
          simp only [M]; rw [Finset.sum_Icc_succ_top (by omega)]
        rw [Finset.sum_Icc_succ_top (by omega), ih hr]
        have hr_sub : r + 1 - 1 = r := by omega
        rw [hr_sub, show Finset.Icc 2 r = insert r (Finset.Icc 2 (r - 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hstep]
        ring
  rw [hsum_eq, habel n (by omega)]
  -- Split M k = log k + E k with |E k| ≤ 12 for k ≥ 2
  let E : ℕ → ℝ := fun k => M k - Real.log (k : ℝ)
  have hE_bound : ∀ k, 2 ≤ k → |E k| ≤ 12 := fun k hk => by
    simp only [E, hM_eq]; exact mertens_first_bound k hk
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have hmono_inv_log : ∀ k : ℕ, 2 ≤ k →
      0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have h1 := hlog_pos k hk
    have h2 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
    have := one_div_le_one_div_of_le h1 h2
    linarith
  -- Error term bound: |E n / log n + ∑_{k=2}^{n-1} E k * (1/log k - 1/log(k+1))| ≤ 24
  have herr_le : |E n / Real.log (n : ℝ) +
      ∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤ 24 := by
    have h1 : |E n / Real.log (n : ℝ)| ≤ 12 / Real.log (n : ℝ) := by
      rw [abs_div, abs_of_pos (hlog_pos n (by omega))]
      exact div_le_div_of_nonneg_right (hE_bound n (by omega)) (hlog_pos n (by omega)).le
    have h2 : |∑ k ∈ Finset.Icc 2 (n - 1),
        E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤
        12 * (1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ)) := by
      calc |∑ k ∈ Finset.Icc 2 (n - 1),
              E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))|
          ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
              |E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
              12 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            rw [abs_mul, abs_of_nonneg (hmono_inv_log k hk.1)]
            exact mul_le_mul_of_nonneg_right (hE_bound k hk.1) (hmono_inv_log k hk.1)
        _ = 12 * ∑ k ∈ Finset.Icc 2 (n - 1),
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = 12 * (1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ)) := by
            congr 1
            have htele : ∀ r : ℕ, 2 ≤ r →
                ∑ k ∈ Finset.Icc 2 (r - 1),
                  (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
                  1 / Real.log (2 : ℝ) - 1 / Real.log (r : ℝ) := by
              intro r hr
              induction r with
              | zero => omega
              | succ s ihs =>
                by_cases hs : s < 2
                · have hs1 : s = 1 := by omega
                  subst hs1; simp
                · push Not at hs
                  have : s + 1 - 1 = s := by omega
                  rw [this, show Finset.Icc 2 s = insert s (Finset.Icc 2 (s - 1)) by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
                  rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihs hs]
                  ring
            exact htele n (by omega)
    have hlog2_inv : 12 * (1 / Real.log (2 : ℝ)) ≤ 24 := by
      have hpos : (0 : ℝ) < Real.log 2 := by linarith
      rw [mul_one_div, div_le_iff₀ hpos]; linarith
    calc |E n / Real.log (n : ℝ) +
            ∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))|
        ≤ |E n / Real.log (n : ℝ)| +
            |∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| :=
          abs_add_le _ _
      _ ≤ 12 / Real.log (n : ℝ) + 12 * (1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ)) := by linarith
      _ = 12 * (1 / Real.log (2 : ℝ)) := by ring
      _ ≤ 24 := hlog2_inv
  -- Main term: 1 + ∑_{k=2}^{n-1} (log(k+1) - log k) / log(k+1)
  have hsplit : M n / Real.log (n : ℝ) +
      ∑ k ∈ Finset.Icc 2 (n - 1), M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      (1 + ∑ k ∈ Finset.Icc 2 (n - 1),
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ)) +
      (E n / Real.log (n : ℝ) +
        ∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
    have hMn : M n / Real.log (n : ℝ) = 1 + E n / Real.log (n : ℝ) := by
      simp only [E]
      have hln : Real.log (n : ℝ) ≠ 0 := ne_of_gt (hlog_pos n (by omega))
      field_simp; ring
    have hsum_split : ∑ k ∈ Finset.Icc 2 (n - 1),
        M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 2 (n - 1),
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hlk : Real.log (k : ℝ) ≠ 0 := ne_of_gt (hlog_pos k hk.1)
      have hlk1 : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (hlog_pos (k + 1) (by omega))
      simp only [E]
      field_simp; ring
    linarith
  -- Compare ∑_{k=2}^{n-1} (log(k+1) - log k) / log(k+1) with log(log n) - log(log 2)
  have hmain_upper : ∑ k ∈ Finset.Icc 2 (n - 1),
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Icc 2 (n - 1),
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have h1 := hlog_pos k hk.1
      have h2 := hlog_pos (k + 1) (by omega)
      have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne'] at h
      have heq : Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) - 1 =
          -((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ)) := by
        field_simp; ring
      linarith
    calc ∑ k ∈ Finset.Icc 2 (n - 1),
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
          have htele : ∀ r : ℕ, 2 ≤ r →
              ∑ k ∈ Finset.Icc 2 (r - 1),
                (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
                Real.log (Real.log (r : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
            intro r hr
            induction r with
            | zero => omega
            | succ s ihs =>
              by_cases hs : s < 2
              · have hs1 : s = 1 := by omega
                subst hs1; simp
              · push Not at hs
                have : s + 1 - 1 = s := by omega
                rw [this, show Finset.Icc 2 s = insert s (Finset.Icc 2 (s - 1)) by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
                rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihs hs]
                ring
          exact htele n (by omega)
  have hmain_lower : Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) - 4 ≤
      ∑ k ∈ Finset.Icc 2 (n - 1),
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 2 (n - 1),
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
          4 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have h1 := hlog_pos k hk.1
      have h2 := hlog_pos (k + 1) (by omega)
      have h1_ge : (1 : ℝ) / 2 ≤ Real.log (k : ℝ) :=
        le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hk.1))
      have h2_ge : (1 : ℝ) / 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 1)))
      have hloglog : Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
        rw [Real.log_div h2.ne' h1.ne'] at h
        have heq : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 =
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
          field_simp
        linarith
      have hd_le : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)) hk_pos)
        rw [Real.log_div (by positivity) hk_pos.ne'] at h
        have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hd_nonneg : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
        have := Real.log_le_log hk_pos hk_le
        linarith
      have hgap : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) -
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
          4 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        have heq : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) -
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) =
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 /
              (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
          field_simp
        rw [heq]
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have hsq_le : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 ≤ 1 / ((k : ℝ) ^ 2) := by
          have := pow_le_pow_left₀ hd_nonneg hd_le 2
          simpa [one_div_pow] using this
        have hden_ge : (1 : ℝ) / 4 ≤ Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by nlinarith
        have hfrac : 1 / ((k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
          rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne', hcast]
          rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
          nlinarith
        calc (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 /
                (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
            ≤ (1 / (k : ℝ) ^ 2) / (1 / 4) := by
              exact div_le_div₀ (by positivity) hsq_le (by norm_num) hden_ge
          _ = 4 * (1 / (k : ℝ) ^ 2) := by ring
          _ ≤ 4 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by gcongr
      linarith
    have hsum_ge := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ge
    have htele1 : ∑ k ∈ Finset.Icc 2 (n - 1),
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
      have htele : ∀ r : ℕ, 2 ≤ r →
          ∑ k ∈ Finset.Icc 2 (r - 1),
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
            Real.log (Real.log (r : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
        intro r hr
        induction r with
        | zero => omega
        | succ s ihs =>
          by_cases hs : s < 2
          · have hs1 : s = 1 := by omega
            subst hs1; simp
          · push Not at hs
            have : s + 1 - 1 = s := by omega
            rw [this, show Finset.Icc 2 s = insert s (Finset.Icc 2 (s - 1)) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihs hs]
            ring
      exact htele n (by omega)
    have htele2 : ∑ k ∈ Finset.Icc 2 (n - 1), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤ 1 := by
      have htele : ∀ r, 1 ≤ r →
          ∑ k ∈ Finset.Icc 2 r, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 - 1 / (r : ℝ) := by
        intro r hr
        induction r with
        | zero => omega
        | succ s ihs =>
          by_cases hs : s = 0
          · subst hs; simp
          · rw [Finset.sum_Icc_succ_top (by omega), ihs (by omega)]
            simp only [Nat.add_sub_cancel]
            ring
      rw [htele (n - 1) (by omega)]
      have : 0 ≤ 1 / ((n - 1 : ℕ) : ℝ) := by positivity
      linarith
    linarith
  have hloglog2_abs : |Real.log (Real.log (2 : ℝ))| ≤ 2 := by
    have h1 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpos : (0 : ℝ) < Real.log 2 := by linarith
    have h2 : Real.log (Real.log (2 : ℝ)) ≤ 0 := Real.log_nonpos hpos.le h1
    have h3 : -1 ≤ Real.log (Real.log (2 : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hpos)
      rw [Real.log_div (by norm_num) hpos.ne', Real.log_one, zero_sub] at this
      have hinv : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
      linarith
    rw [abs_le]; constructor <;> linarith
  rw [hsplit, abs_le]
  rw [abs_le] at herr_le hloglog2_abs
  constructor <;> linarith

/-! ### Section 3: CRT independence / product formula over pairwise coprime moduli -/

/-- For coprime `a, b > 0` and functions `g, h : ℕ → ℝ` that depend only on `n % a` and `n % b`,
the sum of `g n * h n` over `Finset.Icc 1 (a * b)` factors into the product of the two sums. -/
private lemma sum_Icc_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (g h : ℕ → ℝ)
    (hg : ∀ n, g n = g (n % a)) (hh : ∀ n, h n = h (n % b)) :
    ∑ n ∈ Finset.Icc 1 (a * b), g n * h n =
      (∑ x ∈ Finset.range a, g x) * (∑ y ∈ Finset.range b, h y) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  -- First shift Finset.Icc 1 (a * b) to Finset.range (a * b) via n ↦ n % (a * b)
  have hshift : ∑ n ∈ Finset.Icc 1 (a * b), g n * h n =
      ∑ n ∈ Finset.range (a * b), g n * h n := by
    refine Finset.sum_bij (fun n _ => n % (a * b)) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.mpr (Nat.mod_lt n hab)
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_Icc] at hn₁ hn₂
      by_cases h1 : n₁ = a * b <;> by_cases h2 : n₂ = a * b
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; exact heq
    · intro r hr
      simp only [Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · exact ⟨a * b, Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, by simp [hr0]⟩
      · exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mod_eq_of_lt hr⟩
    · intro n _
      rw [hg n, hh n, hg (n % (a * b)), hh (n % (a * b)),
        Nat.mod_mod_of_dvd n (dvd_mul_right a b), Nat.mod_mod_of_dvd n (dvd_mul_left b a)]
  rw [hshift, Finset.sum_mul_sum, ← Finset.sum_product']
  -- Bijection n ↦ (n % a, n % b) from range (a * b) to range a ×ˢ range b
  refine Finset.sum_bij (fun n _ => (n % a, n % b)) ?_ ?_ ?_ ?_
  · intro n _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n ha),
      Finset.mem_range.mpr (Nat.mod_lt n hb)⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_range] at hn₁ hn₂
    have h1 : n₁ % a = n₂ % a := congrArg Prod.fst heq
    have h2 : n₁ % b = n₂ % b := congrArg Prod.snd heq
    have hc : n₁ ≡ n₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hn₁, Nat.mod_eq_of_lt hn₂] at hc
    exact hc
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    let cr := Nat.chineseRemainder hcop p.1 p.2
    refine ⟨cr.val % (a * b), Finset.mem_range.mpr (Nat.mod_lt _ hab), ?_⟩
    ext
    · simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right a b)]
      exact Eq.trans cr.property.1 (Nat.mod_eq_of_lt hp.1)
    · simp only [Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]
      exact Eq.trans cr.property.2 (Nat.mod_eq_of_lt hp.2)
  · intro n _
    rw [hg n, hh n]

/-- Generalized CRT product formula for a finite set of pairwise coprime moduli `m i > 0`. -/
private lemma sum_Icc_prod_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (m : ι → ℕ) (hm_pos : ∀ i ∈ s, 0 < m i)
    (hm_cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, ∀ n, f i n = f i (n % m i)) :
    ∑ n ∈ Finset.Icc 1 (∏ i ∈ s, m i), ∏ i ∈ s, f i n =
      ∏ i ∈ s, ∑ x ∈ Finset.range (m i), f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pos : 0 < m a := hm_pos a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 0 < m i := fun i hi => hm_pos i (Finset.mem_insert_of_mem hi)
    have hs_prod_pos : 0 < ∏ i ∈ s, m i := Finset.prod_pos hs_pos
    have hcop_a : Nat.Coprime (m a) (∏ i ∈ s, m i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      exact hm_cop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : ∑ n ∈ Finset.Icc 1 (m a * ∏ i ∈ s, m i), ∏ i ∈ insert a s, f i n =
        ∑ n ∈ Finset.Icc 1 (m a * ∏ i ∈ s, m i), f a n * ∏ i ∈ s, f i n := by
      refine Finset.sum_congr rfl fun n _ => Finset.prod_insert ha
    rw [hsplit]
    have hg : ∀ n, f a n = f a (n % m a) := hf a (Finset.mem_insert_self a s)
    have hh : ∀ n, (∏ i ∈ s, f i n) = ∏ i ∈ s, f i (n % ∏ j ∈ s, m j) := by
      intro n
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hf i (Finset.mem_insert_of_mem hi) n,
        hf i (Finset.mem_insert_of_mem hi) (n % ∏ j ∈ s, m j),
        Nat.mod_mod_of_dvd n (Finset.dvd_prod_of_mem m hi)]
    rw [sum_Icc_mul_coprime ha_pos hs_prod_pos hcop_a (f a) (fun n => ∏ i ∈ s, f i n) hg hh]
    congr 1
    -- Shift range (∏ i ∈ s, m i) back to Icc 1 (∏ i ∈ s, m i) and apply ih
    have hshift : ∑ y ∈ Finset.range (∏ i ∈ s, m i), ∏ i ∈ s, f i y =
        ∑ y ∈ Finset.Icc 1 (∏ i ∈ s, m i), ∏ i ∈ s, f i y := by
      symm
      refine Finset.sum_bij (fun n _ => n % (∏ i ∈ s, m i)) ?_ ?_ ?_ ?_
      · intro n _; exact Finset.mem_range.mpr (Nat.mod_lt n hs_prod_pos)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_Icc] at hn₁ hn₂
        set P := ∏ i ∈ s, m i
        by_cases h1 : n₁ = P <;> by_cases h2 : n₂ = P
        · omega
        · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; exact heq
      · intro r hr
        simp only [Finset.mem_range] at hr
        by_cases hr0 : r = 0
        · exact ⟨∏ i ∈ s, m i, Finset.mem_Icc.mpr ⟨hs_prod_pos, le_rfl⟩, by simp [hr0]⟩
        · exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mod_eq_of_lt hr⟩
      · intro n _
        exact hh n
    rw [hshift]
    exact ih hs_pos
      (fun i hi j hj hij => hm_cop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 4: Lower bound via Stewart's practical numbers and Fibonacci prime intervals -/

/-- Monotonicity of natural density for sets agreeing on positive integers. -/
private lemma hasDensity_le_of_subset_pos {A B : Set ℕ} {dA dB : ℝ}
    (hA : A.HasDensity dA) (hB : B.HasDensity dB)
    (hsub : ∀ n, 1 ≤ n → n ∈ A → n ∈ B) : dA ≤ dB := by
  classical
  have hB' : Filter.Tendsto (fun b : ℕ => Set.partialDensity B Set.univ b + 1 / (b : ℝ))
      Filter.atTop (nhds (dB + 0)) :=
    hB.add (tendsto_one_div_atTop_nhds_zero_nat)
  rw [add_zero] at hB'
  refine le_of_tendsto_of_tendsto' hA hB' fun b => ?_
  by_cases hb : b = 0
  · subst hb; simp [Set.partialDensity]
  · have hb_pos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have hIio : (Set.Iio b).ncard = b := by
      rw [show Set.Iio b = (Finset.range b : Set ℕ) by ext x; simp, Set.ncard_coe_finset, Finset.card_range]
    rw [hIio]
    have hcard : (A ∩ Set.Iio b).ncard ≤ (B ∩ Set.Iio b).ncard + 1 := by
      have hfinB : (B ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
      have hinc : A ∩ Set.Iio b ⊆ insert 0 (B ∩ Set.Iio b) := by
        intro x hx
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_insert_iff] at hx ⊢
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨hsub x (by omega) hx.1, hx.2⟩
      calc (A ∩ Set.Iio b).ncard
          ≤ (insert 0 (B ∩ Set.Iio b)).ncard := Set.ncard_le_ncard hinc (hfinB.insert 0)
        _ ≤ (B ∩ Set.Iio b).ncard + 1 := Set.ncard_insert_le 0 (B ∩ Set.Iio b)
    have hcardR : ((A ∩ Set.Iio b).ncard : ℝ) ≤ ((B ∩ Set.Iio b).ncard : ℝ) + 1 := by
      exact_mod_cast hcard
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcardR hb_pos.le

/-- Sum of divisors of `m`. -/
private def sigma1 (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- A positive integer `m` is practical if every `s ≤ σ(m)` is a subset sum of `m.divisors`. -/
private def IsPractical (m : ℕ) : Prop :=
  ∀ s ≤ sigma1 m, ∃ S ⊆ m.divisors, S.sum id = s

/-- Every power of `2` has `σ(2^k) = 2^{k+1} - 1` and is practical. -/
private lemma sigma1_two_pow (k : ℕ) : sigma1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  unfold sigma1
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    omega

private lemma isPractical_two_pow (k : ℕ) : IsPractical (2 ^ k) := by
  induction k with
  | zero =>
    intro s hs
    rw [sigma1_two_pow] at hs
    interval_cases s
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ m ih =>
    intro s hs
    rw [sigma1_two_pow] at hs
    have hsub : (2 ^ m).divisors ⊆ (2 ^ (m + 1)).divisors := by
      intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨dvd_trans hd.1 (pow_dvd_pow 2 (Nat.le_succ m)), by positivity⟩
    by_cases hlt : s < 2 ^ (m + 1)
    · have hle : s ≤ sigma1 (2 ^ m) := by rw [sigma1_two_pow]; omega
      obtain ⟨S, hS, hsum⟩ := ih s hle
      exact ⟨S, Finset.Subset.trans hS hsub, hsum⟩
    · push Not at hlt
      have hle : s - 2 ^ (m + 1) ≤ sigma1 (2 ^ m) := by
        rw [sigma1_two_pow]
        have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
        omega
      obtain ⟨S, hS, hsum⟩ := ih (s - 2 ^ (m + 1)) hle
      have hnotmem : 2 ^ (m + 1) ∉ S := by
        intro hmem
        have hd := hS hmem
        have hle2 : 2 ^ (m + 1) ≤ 2 ^ m := Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors hd)
        have : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
        omega
      refine ⟨insert (2 ^ (m + 1)) S, ?_, ?_⟩
      · intro d hd
        simp only [Finset.mem_insert] at hd
        rcases hd with rfl | hd
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
        · exact hsub (hS hd)
      · rw [Finset.sum_insert hnotmem, id_eq, hsum]; omega

/-- Stewart's inductive step: if `m ≥ 1` is practical, `p` is prime with `p ∤ m` and `p ≤ σ(m) + 1`,
then `m * p` is practical and `σ(m * p) = σ(m) * (p + 1)`. -/
private lemma sigma1_mul_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    sigma1 (m * p) = sigma1 m * (p + 1) := by
  unfold sigma1
  have hdisj : Disjoint m.divisors (m.divisors.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [Finset.mem_image] at hd₂
    obtain ⟨d', _, rfl⟩ := hd₂
    exact hndvd (dvd_trans (dvd_mul_left p d') (Nat.dvd_of_mem_divisors hd₁))
  have hdiv : (m * p).divisors = m.divisors ∪ m.divisors.image (· * p) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hdvd, _⟩
      by_cases hpd : p ∣ d
      · obtain ⟨d', rfl⟩ := hpd
        right
        refine ⟨d', ⟨?_, hm.ne'⟩, mul_comm d' p⟩
        exact (Nat.mul_dvd_mul_iff_right hp.pos).mp (by rwa [mul_comm])
      · left
        have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        exact ⟨hcop.dvd_of_dvd_mul_right hdvd, hm.ne'⟩
    · rintro (⟨h1, _⟩ | ⟨d', ⟨h1, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left h1 p, mul_ne_zero hm.ne' hp.ne_zero⟩
      · exact ⟨mul_dvd_mul_right h1 p, mul_ne_zero hm.ne' hp.ne_zero⟩
  rw [hdiv, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ hxy => mul_right_cancel₀ hp.ne_zero hxy),
    ← Finset.sum_mul]
  ring

private lemma isPractical_mul_prime {m p : ℕ} (hm : 0 < m) (hprac : IsPractical m)
    (hp : p.Prime) (hndvd : ¬ p ∣ m) (hle : p ≤ sigma1 m + 1) :
    IsPractical (m * p) := by
  intro s hs
  rw [sigma1_mul_prime hm hp hndvd] at hs
  let q := min (s / p) (sigma1 m)
  let r := s - q * p
  have hq_le : q ≤ sigma1 m := min_le_right _ _
  have hqp_le : q * p ≤ s := by
    calc q * p ≤ (s / p) * p := Nat.mul_le_mul_right p (min_le_left _ _)
      _ ≤ s := Nat.div_mul_le_self s p
  have hr_le : r ≤ sigma1 m := by
    by_cases hcase : s / p ≤ sigma1 m
    · have hq : q = s / p := min_eq_left hcase
      have hr : r = s % p := by
        dsimp only [r]; rw [hq]
        have := Nat.div_add_mod s p
        rw [mul_comm] at this
        omega
      rw [hr]
      have hlt : s % p < p := Nat.mod_lt s hp.pos
      omega
    · push Not at hcase
      have hq : q = sigma1 m := min_eq_right (le_of_lt hcase)
      dsimp only [r]; rw [hq]
      have hmul : sigma1 m * (p + 1) = sigma1 m * p + sigma1 m := by ring
      omega
  obtain ⟨S₁, hS₁, hsum₁⟩ := hprac r hr_le
  obtain ⟨S₂, hS₂, hsum₂⟩ := hprac q hq_le
  have hdisj : Disjoint S₁ (S₂.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [Finset.mem_image] at hd₂
    obtain ⟨d', _, rfl⟩ := hd₂
    have hdvd : d' * p ∣ m := Nat.dvd_of_mem_divisors (hS₁ hd₁)
    exact hndvd (dvd_trans (dvd_mul_left p d') hdvd)
  refine ⟨S₁ ∪ S₂.image (· * p), ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hd₁ | hd₂
    · have := hS₁ hd₁
      rw [Nat.mem_divisors] at this ⊢
      exact ⟨dvd_mul_of_dvd_left this.1 p, mul_ne_zero this.2 hp.ne_zero⟩
    · rw [Finset.mem_image] at hd₂
      obtain ⟨d', hd', rfl⟩ := hd₂
      have := hS₂ hd'
      rw [Nat.mem_divisors] at this ⊢
      exact ⟨mul_dvd_mul_right this.1 p, mul_ne_zero this.2 hp.ne_zero⟩
  · rw [Finset.sum_union hdisj, hsum₁,
      Finset.sum_image (fun x _ y _ hxy => mul_right_cancel₀ hp.ne_zero hxy)]
    have hsum_img : ∑ x ∈ S₂, id (x * p) = (∑ x ∈ S₂, id x) * p := by
      simp only [id_eq, Finset.sum_mul]
    rw [hsum_img, hsum₂]
    omega

/-- Scaled Fibonacci exponent sequence: `a 0 = 200`, `a 1 = 300`, `a (j+2) = a (j+1) + a j`. -/
private def fibExp : ℕ → ℕ
  | 0 => 200
  | 1 => 300
  | j + 2 => fibExp (j + 1) + fibExp j

private lemma fibExp_mono : ∀ j, fibExp j < fibExp (j + 1) := by
  intro j
  induction j with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have : fibExp (m + 2) < fibExp (m + 3) := by
        simp only [fibExp]
        have hpos : 0 < fibExp (m + 1) := by
          have h0 : 200 ≤ fibExp 0 := le_rfl
          clear ih
          induction (m + 1) with
          | zero => decide
          | succ r ihr =>
            cases r with
            | zero => decide
            | succ s => simp only [fibExp]; omega
        omega
      exact this

private lemma fibExp_pos (j : ℕ) : 200 ≤ fibExp j := by
  induction j with
  | zero => decide
  | succ k ih => exact le_trans ih (le_of_lt (fibExp_mono k))

private lemma fibExp_strictMono : StrictMono fibExp :=
  strictMono_nat_of_lt_succ fibExp_mono

private lemma fibExp_step_le_double (j : ℕ) : fibExp (j + 1) ≤ 2 * fibExp j := by
  induction j with
  | zero => decide
  | succ k ih =>
    simp only [fibExp]
    have := fibExp_mono k
    omega

private lemma fibExp_sub_ge (j : ℕ) (hj : 1 ≤ j) :
    100 ≤ fibExp j - fibExp (j - 1) ∧ fibExp j ≤ 3 * (fibExp j - fibExp (j - 1)) := by
  cases j with
  | zero => omega
  | succ m =>
    cases m with
    | zero => decide
    | succ r =>
      have h1 : fibExp (r + 2) - fibExp (r + 1) = fibExp r := by simp [fibExp]
      have h2 := fibExp_pos r
      have h3 := fibExp_step_le_double r
      simp only [Nat.add_sub_cancel, h1]
      constructor
      · omega
      · simp only [fibExp]; omega

private lemma fibExp_ge_pow (j : ℕ) : (200 : ℝ) * ((3 : ℝ) / 2) ^ j ≤ (fibExp j : ℝ) := by
  induction j using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => norm_num [fibExp]
    | 1 => norm_num [fibExp]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [fibExp, Nat.cast_add]
      have hpow : ((3 : ℝ) / 2) ^ (m + 2) ≤ ((3 : ℝ) / 2) ^ (m + 1) + ((3 : ℝ) / 2) ^ m := by
        have hpos : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ m := by positivity
        have : ((3 : ℝ) / 2) ^ (m + 2) = ((3 : ℝ) / 2) ^ m * (9 / 4) := by ring
        have h2 : ((3 : ℝ) / 2) ^ (m + 1) + ((3 : ℝ) / 2) ^ m = ((3 : ℝ) / 2) ^ m * (5 / 2) := by ring
        nlinarith
      nlinarith

/-- Prime interval `P_j = {p prime : 2^{fibExp (j-1)} < p ≤ 2^{fibExp j}}` for `j ≥ 1`. -/
private def primeBlock (j : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ fibExp (j - 1)) (2 ^ fibExp j)).filter Nat.Prime

/-- By Mertens' first theorem, `∑_{p ∈ P_j} 1/p ≥ 1/12` for every `j ≥ 1`. -/
private lemma sum_inv_primeBlock_ge (j : ℕ) (hj : 1 ≤ j) :
    (1 : ℝ) / 12 ≤ ∑ p ∈ primeBlock j, (1 : ℝ) / p := by
  set A := 2 ^ fibExp (j - 1)
  set B := 2 ^ fibExp j
  have hAB : A < B := Nat.pow_lt_pow_right (by decide) (fibExp_mono (j - 1) |>.trans_eq (by congr 1; omega))
  have hA2 : 2 ≤ A := by
    have := fibExp_pos (j - 1)
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hB2 : 2 ≤ B := le_trans hA2 (le_of_lt hAB)
  have hmA := mertens_first_bound A hA2
  have hmB := mertens_first_bound B hB2
  rw [abs_le] at hmA hmB
  -- Split ∑_{p ≤ B} = ∑_{p ≤ A} + ∑_{p ∈ primeBlock j}
  have hsplit : ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, Real.log (p : ℝ) / p =
      (∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, Real.log (p : ℝ) / p) +
      (∑ p ∈ primeBlock j, Real.log (p : ℝ) / p) := by
    rw [← Finset.sum_union]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, primeBlock]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ A
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, le_trans h2 (le_of_lt hAB)⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, primeBlock] at hp1 hp2
      omega
  have hsum_log : Real.log (B : ℝ) - Real.log (A : ℝ) - 24 ≤
      ∑ p ∈ primeBlock j, Real.log (p : ℝ) / p := by linarith
  have hlog_le : ∑ p ∈ primeBlock j, Real.log (p : ℝ) / p ≤
      Real.log (B : ℝ) * ∑ p ∈ primeBlock j, (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hlogp : Real.log (p : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp.1.2)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hlogp hp_pos.le
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogA : Real.log (A : ℝ) = (fibExp (j - 1) : ℝ) * Real.log 2 := by
    simp only [A, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogB : Real.log (B : ℝ) = (fibExp j : ℝ) * Real.log 2 := by
    simp only [B, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have ⟨hdiff_ge, hratio⟩ := fibExp_sub_ge j hj
  have hsub_cast : ((fibExp j - fibExp (j - 1) : ℕ) : ℝ) =
      (fibExp j : ℝ) - (fibExp (j - 1) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt (fibExp_mono (j - 1) |>.trans_eq (by congr 1; omega)))]
  have hdiffR : (100 : ℝ) ≤ (fibExp j : ℝ) - (fibExp (j - 1) : ℝ) := by
    rw [← hsub_cast]; exact_mod_cast hdiff_ge
  have hratioR : (fibExp j : ℝ) ≤ 3 * ((fibExp j : ℝ) - (fibExp (j - 1) : ℝ)) := by
    rw [← hsub_cast]; exact_mod_cast hratio
  have hnum : (fibExp j : ℝ) / 12 ≤ Real.log (B : ℝ) - Real.log (A : ℝ) - 24 := by
    rw [hlogB, hlogA]
    nlinarith
  have hden : Real.log (B : ℝ) ≤ (fibExp j : ℝ) := by
    rw [hlogB]; nlinarith [fibExp_pos j]
  have hfinal : (1 : ℝ) / 12 * Real.log (B : ℝ) ≤
      Real.log (B : ℝ) * ∑ p ∈ primeBlock j, (1 : ℝ) / p := by
    nlinarith
  nlinarith

/-- Product monotonicity for nonnegative real-valued functions on a `Finset`. -/
private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hle a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      hfs hga

/-- Probability that `n` is divisible by at least one prime in `primeBlock j` is at least `1/20`. -/
private lemma one_sub_prod_primeBlock_ge (j : ℕ) (hj : 1 ≤ j) :
    (1 : ℝ) / 20 ≤ 1 - ∏ p ∈ primeBlock j, (1 - (1 : ℝ) / p) := by
  have hprod_le : ∏ p ∈ primeBlock j, (1 - (1 : ℝ) / p) ≤
      Real.exp (-(∑ p ∈ primeBlock j, (1 : ℝ) / p)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod_nonneg (primeBlock j) (fun p => 1 - (1 : ℝ) / p)
      (fun p => Real.exp (-((1 : ℝ) / p))) ?_ ?_
    · intro p hp
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have h1 : (1 : ℝ) / p ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hp'.pos)]
        exact_mod_cast hp'.one_le
      linarith
    · intro p _
      have := Real.add_one_le_exp (-((1 : ℝ) / p))
      linarith
  have hexp_le : Real.exp (-(∑ p ∈ primeBlock j, (1 : ℝ) / p)) ≤ Real.exp (-(1 : ℝ) / 12) := by
    apply Real.exp_le_exp.mpr
    linarith [sum_inv_primeBlock_ge j hj]
  have hexp_num : Real.exp (-(1 : ℝ) / 12) ≤ 19 / 20 := by
    have h1 : (13 : ℝ) / 12 ≤ Real.exp (1 / 12) := by
      linarith [Real.add_one_le_exp ((1 : ℝ) / 12)]
    rw [show -(1 : ℝ) / 12 = -(1 / 12 : ℝ) by ring, Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp (1 / 12) := Real.exp_pos _
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- Lower bound: for all sufficiently large `t`, the density `dₜ` of `DivisorSumSet t` satisfies
`1 / (log t) ^ 13 < dₜ`. -/
private lemma divisorSumSet_density_lower :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ dₜ : ℝ, (DivisorSumSet t).HasDensity dₜ →
      1 / Real.log (t : ℝ) ^ (13 : ℝ) < dₜ := by
  -- Choose T₀ large enough so log t > 2^300 * 400 and t ≥ 100
  obtain ⟨C2, hC2_eq, hC2_ge1⟩ : ∃ C2 : ℝ, C2 = (2 : ℝ) ^ 300 ∧ 1 ≤ C2 :=
    ⟨(2 : ℝ) ^ 300, rfl, one_le_pow₀ (by norm_num)⟩
  have hlog_tendsto : Filter.Tendsto (fun t : ℕ => Real.log (t : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_tendsto.eventually_gt_atTop (C2 * 400),
    Filter.eventually_ge_atTop 100] with t hlog_big ht100 dₜ hdₜ
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (t : ℝ) := by linarith only [hC2_ge1, hlog_big]
  have hlog_pos : (0 : ℝ) < Real.log (t : ℝ) := by linarith only [hlog_ge2]
  have hloglog_pos : (0 : ℝ) < Real.log (Real.log (t : ℝ)) := Real.log_pos (by linarith only [hlog_ge2])
  -- Let k = ⌈3 * log (log t)⌉₊ + 1
  let k : ℕ := Nat.ceil (3 * Real.log (Real.log (t : ℝ))) + 1
  have hk_ge : 3 * Real.log (Real.log (t : ℝ)) ≤ (k : ℝ) := by
    have h1 := Nat.le_ceil (3 * Real.log (Real.log (t : ℝ)))
    have h2 : (Nat.ceil (3 * Real.log (Real.log (t : ℝ))) : ℝ) ≤ (k : ℝ) := by
      dsimp only [k]; push_cast; linarith
    linarith
  have hk_le : (k : ℝ) ≤ 3 * Real.log (Real.log (t : ℝ)) + 2 := by
    dsimp only [k]
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 * Real.log (Real.log (t : ℝ)))
    push_cast; linarith
  -- Show t ≤ 2 ^ (fibExp (k + 1))
  have ht_le_pow : t ≤ 2 ^ fibExp (k + 1) := by
    have hlog32 : (1 : ℝ) / 3 ≤ Real.log ((3 : ℝ) / 2) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      rw [show (2 : ℝ) / 3 = ((3 : ℝ) / 2)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hpow_ge : Real.log (t : ℝ) ≤ ((3 : ℝ) / 2) ^ k := by
      rw [← Real.exp_log hlog_pos,
        show ((3 : ℝ) / 2) ^ k = Real.exp ((k : ℝ) * Real.log ((3 : ℝ) / 2)) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hfib_ge : 200 * Real.log (t : ℝ) ≤ (fibExp (k + 1) : ℝ) := by
      have h1 := fibExp_ge_pow k
      have h2 : (fibExp k : ℝ) ≤ (fibExp (k + 1) : ℝ) := by
        exact_mod_cast le_of_lt (fibExp_mono k)
      nlinarith
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
      linarith
    have hreal : (t : ℝ) < ((2 ^ fibExp (k + 1) : ℕ) : ℝ) := by
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      rw [← Real.exp_log ht_pos, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) ^ fibExp (k + 1) = Real.exp ((fibExp (k + 1) : ℝ) * Real.log 2) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
      apply Real.exp_lt_exp.mpr
      have hfib_nonneg : (0 : ℝ) ≤ (fibExp (k + 1) : ℝ) := by positivity
      have hmul : 100 * Real.log (t : ℝ) ≤ (fibExp (k + 1) : ℝ) * Real.log 2 := by
        calc 100 * Real.log (t : ℝ) = (200 * Real.log (t : ℝ)) * (1 / 2) := by ring
          _ ≤ (fibExp (k + 1) : ℝ) * Real.log 2 :=
            mul_le_mul hfib_ge hlog2_ge (by norm_num) hfib_nonneg
      calc Real.log (t : ℝ) < 100 * Real.log (t : ℝ) := by linarith only [hlog_pos]
        _ ≤ (fibExp (k + 1) : ℝ) * Real.log 2 := hmul
    exact_mod_cast le_of_lt hreal
  -- Define A = {n : ℕ | 2^300 ∣ n ∧ ∀ j ∈ Icc 1 k, ∃ p ∈ primeBlock j, p ∣ n}
  let A : Set ℕ := {n | 2 ^ 300 ∣ n ∧ ∀ j ∈ Finset.Icc 1 k, ∃ p ∈ primeBlock j, p ∣ n}
  -- Every positive n ∈ A lies in DivisorSumSet t
  have hA_sub : ∀ n, 1 ≤ n → n ∈ A → n ∈ DivisorSumSet t := by
    intro n hn ⟨h2dvd, hall⟩
    -- Build m_r by induction for 0 ≤ r ≤ k: m_r ∣ n, IsPractical m_r, 2^(fibExp (r+1)) - 1 ≤ σ(m_r),
    -- and every prime dividing m_r is ≤ 2^(fibExp r).
    have hbuild : ∀ r ≤ k, ∃ m : ℕ, 0 < m ∧ m ∣ n ∧ IsPractical m ∧
        2 ^ fibExp (r + 1) ≤ sigma1 m + 1 ∧
        ∀ p, p.Prime → p ∣ m → p ≤ 2 ^ fibExp r := by
      intro r hr
      induction r with
      | zero =>
        refine ⟨2 ^ 300, by positivity, h2dvd, isPractical_two_pow 300, ?_, ?_⟩
        · rw [sigma1_two_pow]
          have h300 : fibExp 1 = 300 := rfl
          rw [h300]
          let b0 : ℕ := 300
          have h1 : 1 ≤ 2 ^ (b0 + 1) := Nat.one_le_pow (b0 + 1) 2 (by omega)
          have h2 : 2 ^ b0 ≤ 2 ^ (b0 + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ b0)
          change 2 ^ b0 ≤ 2 ^ (b0 + 1) - 1 + 1
          rw [Nat.sub_add_cancel h1]
          exact h2
        · intro p hp hpdvd
          have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd)
          rw [hp2]
          exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ fibExp 0))
      | succ r ih =>
        obtain ⟨m, hm_pos, hm_dvd, hm_prac, hm_sig, hm_pmax⟩ := ih (by omega)
        obtain ⟨p, hp_mem, hp_dvd_n⟩ := hall (r + 1) (Finset.mem_Icc.mpr ⟨by omega, hr⟩)
        simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc, Nat.add_sub_cancel] at hp_mem
        have hp_prime : p.Prime := hp_mem.2
        have hp_gt : 2 ^ fibExp r < p := hp_mem.1.1
        have hp_le : p ≤ 2 ^ fibExp (r + 1) := hp_mem.1.2
        have hp_ndvd : ¬ p ∣ m := fun h => by
          have := hm_pmax p hp_prime h
          omega
        have hcop : Nat.Coprime m p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd).symm
        refine ⟨m * p, mul_pos hm_pos hp_prime.pos, hcop.mul_dvd_of_dvd_of_dvd hm_dvd hp_dvd_n,
          isPractical_mul_prime hm_pos hm_prac hp_prime hp_ndvd (le_trans hp_le hm_sig), ?_, ?_⟩
        · rw [sigma1_mul_prime hm_pos hp_prime hp_ndvd]
          have hsig_ge : 2 ^ fibExp (r + 1) - 1 ≤ sigma1 m := by omega
          have hpow_ge : 2 ^ fibExp (r + 1) * 2 ^ fibExp r ≤ (sigma1 m + 1) * p := by
            have : 2 ^ fibExp r + 1 ≤ p := hp_gt
            nlinarith
          have hsig_pos : 1 ≤ sigma1 m := by
            have : 2 ≤ 2 ^ fibExp (r + 1) := le_trans (by decide : 2 ≤ 2 ^ 1)
              (Nat.pow_le_pow_right (by decide) (by have := fibExp_pos (r + 1); omega))
            omega
          have hexp_eq : fibExp (r + 2) = fibExp (r + 1) + fibExp r := rfl
          rw [hexp_eq, pow_add]
          -- (σ(m) + 1) * p ≤ σ(m) * (p + 1) + 1? Wait: σ(m)*(p+1) + 1 = σ(m)*p + σ(m) + 1 ≥ σ(m)*p + p = (σ(m)+1)*p!
          have hp_le_sig : p ≤ sigma1 m + 1 := le_trans hp_le hm_sig
          nlinarith
        · intro q hq hqdvd
          rcases hq.dvd_mul.mp hqdvd with hqm | hqp
          · exact le_trans (hm_pmax q hq hqm)
              (Nat.pow_le_pow_right (by decide) (le_of_lt (fibExp_mono r)))
          · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
            rw [hqeq]; exact hp_le
    obtain ⟨m, _, hm_dvd, hm_prac, hm_sig, _⟩ := hbuild k le_rfl
    have ht_lt_pow : t < 2 ^ fibExp (k + 1) := by
      have hlog32 : (1 : ℝ) / 3 ≤ Real.log ((3 : ℝ) / 2) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
        rw [show (2 : ℝ) / 3 = ((3 : ℝ) / 2)⁻¹ by norm_num, Real.log_inv] at h
        linarith
      have hpow_ge : Real.log (t : ℝ) ≤ ((3 : ℝ) / 2) ^ k := by
        rw [← Real.exp_log hlog_pos,
          show ((3 : ℝ) / 2) ^ k = Real.exp ((k : ℝ) * Real.log ((3 : ℝ) / 2)) by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
        apply Real.exp_le_exp.mpr; nlinarith
      have hfib_ge : 200 * Real.log (t : ℝ) ≤ (fibExp (k + 1) : ℝ) := by
        have h1 := fibExp_ge_pow k
        have h2 : (fibExp k : ℝ) ≤ (fibExp (k + 1) : ℝ) := by
          exact_mod_cast le_of_lt (fibExp_mono k)
        nlinarith
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h; linarith
      have hreal : (t : ℝ) < ((2 ^ fibExp (k + 1) : ℕ) : ℝ) := by
        have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
        rw [← Real.exp_log ht_pos, Nat.cast_pow, Nat.cast_ofNat,
          show (2 : ℝ) ^ fibExp (k + 1) = Real.exp ((fibExp (k + 1) : ℝ) * Real.log 2) by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
        apply Real.exp_lt_exp.mpr
        have hfib_nonneg : (0 : ℝ) ≤ (fibExp (k + 1) : ℝ) := by positivity
        have hmul : 100 * Real.log (t : ℝ) ≤ (fibExp (k + 1) : ℝ) * Real.log 2 := by
          calc 100 * Real.log (t : ℝ) = (200 * Real.log (t : ℝ)) * (1 / 2) := by ring
            _ ≤ (fibExp (k + 1) : ℝ) * Real.log 2 :=
              mul_le_mul hfib_ge hlog2_ge (by norm_num) hfib_nonneg
        calc Real.log (t : ℝ) < 100 * Real.log (t : ℝ) := by linarith only [hlog_pos]
          _ ≤ (fibExp (k + 1) : ℝ) * Real.log 2 := hmul
      exact_mod_cast hreal
    have ht_le_sig : t ≤ sigma1 m := by omega
    obtain ⟨S, hS, hsum⟩ := hm_prac t ht_le_sig
    refine ⟨S, ?_, hsum.symm⟩
    intro d hd
    have hd_m := hS hd
    rw [Nat.mem_divisors] at hd_m ⊢
    exact ⟨dvd_trans hd_m.1 hm_dvd, by omega⟩
  -- Compute exact density of A via CRT over moduli M_0 = 2^300 and M_j = ∏_{p ∈ primeBlock j} p
  let modFn : ℕ → ℕ := fun j => if j = 0 then 2 ^ 300 else ∏ p ∈ primeBlock j, p
  let M₀ : ℕ := ∏ j ∈ Finset.Icc 0 k, modFn j
  have hmod_pos : ∀ j ∈ Finset.Icc 0 k, 0 < modFn j := by
    intro j _
    dsimp only [modFn]
    split_ifs
    · positivity
    · exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hM₀_pos : 0 < M₀ := Finset.prod_pos hmod_pos
  have hmod_cop : ∀ i ∈ Finset.Icc 0 k, ∀ j ∈ Finset.Icc 0 k, i ≠ j →
      Nat.Coprime (modFn i) (modFn j) := by
    intro i _ j _ hij
    dsimp only [modFn]
    split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    · refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_mem := hp
      simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
      have hp_gt2 : 2 < p := lt_of_le_of_lt
        (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by have := fibExp_pos (j - 1); omega)))
        hp_mem.1.1
      set_option exponentiation.threshold 301 in
      exact ((Nat.coprime_primes Nat.prime_two hp_mem.2).mpr (Nat.ne_of_lt hp_gt2)).pow_left 300
    · refine Nat.Coprime.prod_left fun p hp => ?_
      have hp_mem := hp
      simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
      have hp_gt2 : 2 < p := lt_of_le_of_lt
        (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by have := fibExp_pos (i - 1); omega)))
        hp_mem.1.1
      set_option exponentiation.threshold 301 in
      exact ((Nat.coprime_primes hp_mem.2 Nat.prime_two).mpr (Nat.ne_of_gt hp_gt2)).pow_right 300
    · refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc] at hp hq
      refine (Nat.coprime_primes hp.2 hq.2).mpr ?_
      intro heq; subst heq
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : fibExp i ≤ fibExp (j - 1) := fibExp_strictMono.monotone (by omega)
        have : 2 ^ fibExp i ≤ 2 ^ fibExp (j - 1) := Nat.pow_le_pow_right (by decide) hle
        omega
      · have hle : fibExp j ≤ fibExp (i - 1) := fibExp_strictMono.monotone (by omega)
        have : 2 ^ fibExp j ≤ 2 ^ fibExp (i - 1) := Nat.pow_le_pow_right (by decide) hle
        omega
  -- Periodicity of A mod M₀
  have hA_per : ∀ n, 1 ≤ n → (n ∈ A ↔ n + M₀ ∈ A) := by
    intro n _
    have h0dvd : 2 ^ 300 ∣ M₀ := by
      have h := Finset.dvd_prod_of_mem modFn (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩)
      simpa only [modFn, ↓reduceIte] using h
    have hjdvd : ∀ j ∈ Finset.Icc 1 k, ∀ p ∈ primeBlock j, p ∣ M₀ := by
      intro j hj p hp
      have hj0 : j ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2⟩
      have h1 : modFn j ∣ M₀ := Finset.dvd_prod_of_mem modFn hj0
      have hjne : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
      simp only [modFn, hjne, ↓reduceIte] at h1
      exact dvd_trans (Finset.dvd_prod_of_mem id hp) h1
    constructor
    · rintro ⟨h2, hall⟩
      refine ⟨dvd_add h2 h0dvd, fun j hj => ?_⟩
      obtain ⟨p, hp, hpdvd⟩ := hall j hj
      exact ⟨p, hp, dvd_add hpdvd (hjdvd j hj p hp)⟩
    · rintro ⟨h2, hall⟩
      refine ⟨(Nat.dvd_add_left h0dvd).mp h2, fun j hj => ?_⟩
      obtain ⟨p, hp, hpdvd⟩ := hall j hj
      exact ⟨p, hp, (Nat.dvd_add_left (hjdvd j hj p hp)).mp hpdvd⟩
  have hA_dens := hasDensity_of_periodic hM₀_pos hA_per
  have hd_ge : (({n ∈ Finset.Icc 1 M₀ | n ∈ A}).card : ℝ) / (M₀ : ℝ) ≤ dₜ :=
    hasDensity_le_of_subset_pos hA_dens hdₜ hA_sub
  -- Express card {n ∈ Icc 1 M₀ | n ∈ A} as a CRT product
  let f : ℕ → ℕ → ℝ := fun j n =>
    if j = 0 then (if 2 ^ 300 ∣ n then 1 else 0)
    else (if ∃ p ∈ primeBlock j, p ∣ n then 1 else 0)
  have hf_mod : ∀ j ∈ Finset.Icc 0 k, ∀ n, f j n = f j (n % modFn j) := by
    intro j _ n
    by_cases hj : j = 0
    · simp only [f, modFn, hj, ↓reduceIte]
      have hiff : (2 ^ 300 ∣ n) ↔ (2 ^ 300 ∣ n % 2 ^ 300) := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
      simp only [hiff]
    · simp only [f, modFn, hj, ↓reduceIte]
      have hiff : (∃ p ∈ primeBlock j, p ∣ n) ↔ (∃ p ∈ primeBlock j, p ∣ n % ∏ q ∈ primeBlock j, q) := by
        refine exists_congr fun p => and_congr_right fun hp => ?_
        have hpdvd : p ∣ ∏ q ∈ primeBlock j, q := Finset.dvd_prod_of_mem id hp
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd n hpdvd]
      simp [hiff]
  have hcard_eq : (({n ∈ Finset.Icc 1 M₀ | n ∈ A}).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 M₀, ∏ j ∈ Finset.Icc 0 k, f j n := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnA : n ∈ A
    · simp only [hnA, ↓reduceIte, Nat.cast_one]
      symm
      refine Finset.prod_eq_one fun j hj => ?_
      by_cases hj0 : j = 0
      · simp only [f, hj0, ↓reduceIte, hnA.1]
      · simp only [Finset.mem_Icc] at hj
        have hmem := hnA.2 j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)
        simp only [f, hj0, ↓reduceIte, hmem]
    · simp only [hnA, ↓reduceIte, Nat.cast_zero]
      symm
      refine Finset.prod_eq_zero_iff.mpr ?_
      by_cases h2 : 2 ^ 300 ∣ n
      · have hnot : ¬ ∀ j ∈ Finset.Icc 1 k, ∃ p ∈ primeBlock j, p ∣ n := fun h => hnA ⟨h2, h⟩
        push Not at hnot
        obtain ⟨j, hj, hnoj⟩ := hnot
        simp only [Finset.mem_Icc] at hj
        refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj.2⟩, ?_⟩
        have hjne : j ≠ 0 := by omega
        simp only [f, hjne, ↓reduceIte]
        exact ite_eq_right (by push Not; exact hnoj)
      · refine ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩, ?_⟩
        simp only [f, ↓reduceIte, h2]
  have hprod_eq := sum_Icc_prod_coprime (Finset.Icc 0 k) modFn hmod_pos hmod_cop f hf_mod
  -- Evaluate each factor: for j = 0 it is 1 / 2^300; for j ≥ 1 it is ≥ 1 / 20
  have hfac0 : (∑ x ∈ Finset.range (modFn 0), f 0 x) / (modFn 0 : ℝ) = 1 / ((2 : ℝ) ^ 300) := by
    have hsum : ∑ x ∈ Finset.range (2 ^ 300), (if 2 ^ 300 ∣ x then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp only [dvd_zero, ↓reduceIte]
      · intro b hb hb0
        simp only [Finset.mem_range] at hb
        have hndvd : ¬ 2 ^ 300 ∣ b := fun h => by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h; omega
        simp only [hndvd, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_range.mpr (by positivity)) h
    simp only [modFn, f, ↓reduceIte, hsum, Nat.cast_pow, Nat.cast_ofNat]
  have hfac_j : ∀ j ∈ Finset.Icc 1 k,
      (1 : ℝ) / 20 ≤ (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjne : j ≠ 0 := by omega
    have hmj_pos : (0 : ℝ) < (modFn j : ℝ) := by
      exact_mod_cast hmod_pos j (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj).2⟩)
    -- Complement: ∑_{x < modFn j} (1 - f j x) = ∑_{x ∈ Icc 1 (modFn j)} ∏_{p ∈ primeBlock j} (if p ∣ x then 0 else 1)
    let g : ℕ → ℕ → ℝ := fun p x => if p ∣ x then 0 else 1
    have hcomp_eq : (modFn j : ℝ) - ∑ x ∈ Finset.range (modFn j), f j x =
        ∑ x ∈ Finset.Icc 1 (∏ p ∈ primeBlock j, p), ∏ p ∈ primeBlock j, g p x := by
      have h1 : (modFn j : ℝ) - ∑ x ∈ Finset.range (modFn j), f j x =
          ∑ x ∈ Finset.range (modFn j), (1 - f j x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [h1]
      have hmodj : modFn j = ∏ p ∈ primeBlock j, p := by simp only [modFn, hjne, ↓reduceIte]
      rw [hmodj]
      have hposP : 0 < ∏ p ∈ primeBlock j, p :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      have hshift : ∑ x ∈ Finset.range (∏ p ∈ primeBlock j, p), (1 - f j x) =
          ∑ x ∈ Finset.Icc 1 (∏ p ∈ primeBlock j, p), (1 - f j x) := by
        symm
        refine Finset.sum_bij (fun n _ => n % ∏ p ∈ primeBlock j, p) ?_ ?_ ?_ ?_
        · intro n _; exact Finset.mem_range.mpr (Nat.mod_lt n hposP)
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_Icc] at hn₁ hn₂
          set P := ∏ p ∈ primeBlock j, p
          by_cases h1 : n₁ = P <;> by_cases h2 : n₂ = P
          · omega
          · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; exact heq
        · intro r hr
          simp only [Finset.mem_range] at hr
          by_cases hr0 : r = 0
          · exact ⟨∏ p ∈ primeBlock j, p, Finset.mem_Icc.mpr ⟨hposP, le_rfl⟩, by simp [hr0]⟩
          · exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mod_eq_of_lt hr⟩
        · intro n _
          have := hf_mod j (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj).2⟩) n
          rw [hmodj] at this
          rw [this]
      rw [hshift]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f, g]
      simp only [hjne, ↓reduceIte]
      by_cases hex : ∃ p ∈ primeBlock j, p ∣ x
      · simp only [hex, ↓reduceIte, sub_self]
        symm
        obtain ⟨p, hp, hpdvd⟩ := hex
        exact Finset.prod_eq_zero hp (by simp [hpdvd])
      · simp only [hex, ↓reduceIte, sub_zero]
        symm
        refine Finset.prod_eq_one fun p hp => ?_
        have hndvd : ¬ p ∣ x := fun h => hex ⟨p, hp, h⟩
        simp [hndvd]
    have hcrt_j := sum_Icc_prod_coprime (primeBlock j) (fun p => p)
      (fun p hp => (Finset.mem_filter.mp hp).2.pos)
      (fun p hp q hq hpq => (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq)
      g
      (fun p _ n => by
        dsimp only [g]
        congr 1; exact propext (by rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]))
    have hprod_g : ∑ x ∈ Finset.Icc 1 (∏ p ∈ primeBlock j, p), ∏ p ∈ primeBlock j, g p x =
        ∏ p ∈ primeBlock j, ((p : ℝ) - 1) := by
      rw [hcrt_j]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have hsum_p : ∑ x ∈ Finset.range p, g p x = (p : ℝ) - 1 := by
        have hp_pos := hp'.pos
        have h1 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp)]
        have h0 : g p 0 = 0 := by simp [g]
        have hrest : ∑ x ∈ Finset.Ico 1 p, g p x = ((p - 1 : ℕ) : ℝ) := by
          have : ∀ x ∈ Finset.Ico 1 p, g p x = 1 := fun x hx => by
            simp only [Finset.mem_Ico] at hx
            have hndvd : ¬ p ∣ x := fun h => by
              have hle := Nat.le_of_dvd (by omega : 0 < x) h
              omega
            simp [g, hndvd]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [h0, zero_add, hrest, Nat.cast_sub hp'.one_le, Nat.cast_one]
      exact hsum_p
    have hdiv_eq : 1 - (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) =
        ∏ p ∈ primeBlock j, (1 - (1 : ℝ) / p) := by
      have h1 : 1 - (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) =
          ((modFn j : ℝ) - ∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) := by
        field_simp
      rw [h1, hcomp_eq, hprod_g]
      have hmodj : (modFn j : ℝ) = ∏ p ∈ primeBlock j, (p : ℝ) := by
        simp only [modFn, hjne, ↓reduceIte, Nat.cast_prod]
      rw [hmodj, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      field_simp
    linarith [one_sub_prod_primeBlock_ge j hj1]
  -- Combine CRT factors: d_t ≥ (1/2^300) * (1/20)^k
  have hd_prod : (1 / ((2 : ℝ) ^ 300)) * ((1 : ℝ) / 20) ^ k ≤ dₜ := by
    have hM₀_cast : (M₀ : ℝ) = ∏ j ∈ Finset.Icc 0 k, (modFn j : ℝ) := by
      simp [M₀, Nat.cast_prod]
    have hA_val : (({n ∈ Finset.Icc 1 M₀ | n ∈ A}).card : ℝ) / (M₀ : ℝ) =
        ∏ j ∈ Finset.Icc 0 k, (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) := by
      rw [hcard_eq, hprod_eq, hM₀_cast, ← Finset.prod_div_distrib]
    have hsplit_prod : ∏ j ∈ Finset.Icc 0 k, (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) =
        ((∑ x ∈ Finset.range (modFn 0), f 0 x) / (modFn 0 : ℝ)) *
          ∏ j ∈ Finset.Icc 1 k, (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) := by
      have h0 : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.prod_insert (by simp)]
    have hge_prod : ((1 : ℝ) / 20) ^ k ≤
        ∏ j ∈ Finset.Icc 1 k, (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) := by
      calc ((1 : ℝ) / 20) ^ k = ∏ _j ∈ Finset.Icc 1 k, ((1 : ℝ) / 20) := by
            rw [Finset.prod_const, Nat.card_Icc]; simp
        _ ≤ ∏ j ∈ Finset.Icc 1 k, (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) :=
            prod_le_prod_nonneg (Finset.Icc 1 k) (fun _ => (1 : ℝ) / 20)
              (fun j => (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ))
              (fun _ _ => by norm_num) hfac_j
    have hnonneg0 : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ 300) := by positivity
    calc (1 / ((2 : ℝ) ^ 300)) * ((1 : ℝ) / 20) ^ k
        ≤ (1 / ((2 : ℝ) ^ 300)) *
            ∏ j ∈ Finset.Icc 1 k, (∑ x ∈ Finset.range (modFn j), f j x) / (modFn j : ℝ) :=
          mul_le_mul_of_nonneg_left hge_prod hnonneg0
      _ = (({n ∈ Finset.Icc 1 M₀ | n ∈ A}).card : ℝ) / (M₀ : ℝ) := by
          rw [hA_val, hsplit_prod, hfac0]
      _ ≤ dₜ := hd_ge
  -- Finally show 1 / (log t)^13 < (1 / 2^300) * (1 / 20)^k
  have hpow20 : (1 / 400 : ℝ) * (Real.log (t : ℝ)) ^ (-12 : ℝ) ≤ ((1 : ℝ) / 20) ^ k := by
    have h1 : ((1 : ℝ) / 20) ^ k = Real.exp (-(k : ℝ) * Real.log 20) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 20),
        ← Real.exp_neg]
      ring_nf
    have h2 : (1 / 400 : ℝ) * (Real.log (t : ℝ)) ^ (-12 : ℝ) =
        Real.exp (-(2 * Real.log 20 + 12 * Real.log (Real.log (t : ℝ)))) := by
      rw [Real.rpow_def_of_pos hlog_pos]
      have h400 : (1 / 400 : ℝ) = Real.exp (-(2 * Real.log 20)) := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log 20 = ((2 : ℕ) : ℝ) * Real.log 20 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 20)]
        norm_num
      rw [h400, ← Real.exp_add]
      ring_nf
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hlog20_le4 : Real.log (20 : ℝ) ≤ 4 := by
      have he : (64 : ℝ) / 27 ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp ((1 : ℝ) / 3)
        have h3 : Real.exp 1 = (Real.exp (1 / 3)) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) (by linarith : (4 : ℝ) / 3 ≤ Real.exp (1 / 3)) 3
        linarith [show ((4 : ℝ) / 3) ^ 3 = 64 / 27 by norm_num]
      have h20 : (20 : ℝ) ≤ Real.exp 4 := by
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        have : ((64 : ℝ) / 27) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
        linarith [show (20 : ℝ) ≤ ((64 : ℝ) / 27) ^ 4 by norm_num]
      calc Real.log (20 : ℝ) ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h20
        _ = 4 := Real.log_exp 4
    have hlog20_nonneg : 0 ≤ Real.log (20 : ℝ) := Real.log_nonneg (by norm_num)
    nlinarith
  have hfinal_lt : 1 / Real.log (t : ℝ) ^ (13 : ℝ) < (1 / ((2 : ℝ) ^ 300)) * ((1 : ℝ) / 20) ^ k := by
    have hpow13 : Real.log (t : ℝ) ^ (13 : ℝ) = Real.log (t : ℝ) * Real.log (t : ℝ) ^ (12 : ℝ) := by
      rw [← Real.rpow_one_add' hlog_pos.le (by norm_num : (1 : ℝ) + 12 ≠ 0)]; norm_num
    have h12_pos : (0 : ℝ) < Real.log (t : ℝ) ^ (12 : ℝ) := Real.rpow_pos_of_pos hlog_pos 12
    have hinv12 : Real.log (t : ℝ) ^ (-12 : ℝ) = 1 / Real.log (t : ℝ) ^ (12 : ℝ) := by
      rw [Real.rpow_neg hlog_pos.le, one_div]
    have hstep1 : 1 / Real.log (t : ℝ) ^ (13 : ℝ) <
        (1 / C2) * ((1 / 400 : ℝ) * Real.log (t : ℝ) ^ (-12 : ℝ)) := by
      rw [hpow13, hinv12]
      have hconst_pos : (0 : ℝ) < C2 * 400 := by positivity
      have hlt_inv : 1 / Real.log (t : ℝ) < 1 / (C2 * 400) :=
        one_div_lt_one_div_of_lt hconst_pos hlog_big
      have hmul := mul_lt_mul_of_pos_right hlt_inv (div_pos one_pos h12_pos)
      calc 1 / (Real.log (t : ℝ) * Real.log (t : ℝ) ^ (12 : ℝ))
          = (1 / Real.log (t : ℝ)) * (1 / Real.log (t : ℝ) ^ (12 : ℝ)) := by ring
        _ < (1 / (C2 * 400)) * (1 / Real.log (t : ℝ) ^ (12 : ℝ)) := hmul
        _ = (1 / C2) * ((1 / 400 : ℝ) * (1 / Real.log (t : ℝ) ^ (12 : ℝ))) := by ring
    exact lt_of_lt_of_le hstep1 (by rw [hC2_eq]; exact mul_le_mul_of_nonneg_left hpow20 (by positivity))
  exact lt_of_lt_of_le hfinal_lt hd_prod

/-! ### Section 5: Upper bound via truncated Ω, CRT moments, and Chebyshev-Wirsing -/

/-- Sum of `f` over `Icc 1 (Q * R)` equals `R` times the sum over `Icc 1 Q` when `f n = f (n % Q)`. -/
private lemma sum_Icc_mul_periodic {Q R : ℕ} (hQ : 0 < Q) (hR : 0 < R)
    (f : ℕ → ℝ) (hf : ∀ n, f n = f (n % Q)) :
    ∑ n ∈ Finset.Icc 1 (Q * R), f n = (R : ℝ) * ∑ n ∈ Finset.Icc 1 Q, f n := by
  have hQR : 0 < Q * R := mul_pos hQ hR
  -- Shift Icc 1 N to range N
  have hshift : ∀ N, 0 < N → Q ∣ N →
      ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f n := by
    intro N hN hQN
    refine Finset.sum_bij (fun n _ => n % N) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.mpr (Nat.mod_lt n hN)
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_Icc] at hn₁ hn₂
      by_cases h1 : n₁ = N <;> by_cases h2 : n₂ = N
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; exact heq
    · intro r hr
      simp only [Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · exact ⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩, by simp [hr0]⟩
      · exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mod_eq_of_lt hr⟩
    · intro n _
      rw [hf n, hf (n % N), Nat.mod_mod_of_dvd n hQN]
  rw [hshift (Q * R) hQR (dvd_mul_right Q R), hshift Q hQ dvd_rfl]
  -- Partition range (Q * R) via (q, r) ∈ range R × range Q ↦ q * Q + r
  have hbij : ∑ n ∈ Finset.range (Q * R), f n =
      ∑ p ∈ Finset.range R ×ˢ Finset.range Q, f (p.1 * Q + p.2) := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 * Q + p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      have : p.1 * Q + p.2 < (p.1 + 1) * Q := by nlinarith
      have : (p.1 + 1) * Q ≤ R * Q := Nat.mul_le_mul_right Q (by omega)
      nlinarith
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have hdiv : (p₁.1 * Q + p₁.2) / Q = p₁.1 := by
        rw [mul_comm p₁.1 Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt hp₁.2, add_zero]
      have hdiv2 : (p₂.1 * Q + p₂.2) / Q = p₂.1 := by
        rw [mul_comm p₂.1 Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt hp₂.2, add_zero]
      have hmod1 : (p₁.1 * Q + p₁.2) % Q = p₁.2 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₁.2]
      have hmod2 : (p₂.1 * Q + p₂.2) % Q = p₂.2 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₂.2]
      ext
      · rw [← hdiv, ← hdiv2, heq]
      · rw [← hmod1, ← hmod2, heq]
    · intro n hn
      simp only [Finset.mem_range] at hn
      refine ⟨(n / Q, n % Q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_range.mpr (Nat.mod_lt n hQ)⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by linarith)
      · rw [mul_comm]; exact Nat.div_add_mod n Q
    · intro p _; rfl
  rw [hbij, Finset.sum_product]
  have hinner : ∀ q ∈ Finset.range R, ∑ r ∈ Finset.range Q, f (q * Q + r) =
      ∑ r ∈ Finset.range Q, f r := by
    intro q _
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    rw [hf (q * Q + r), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Truncated `p`-adic valuation `ν_{p, K}(n) = K` if `p^K ∣ n`, else `v_p(n)`. -/
private def truncVal (p K n : ℕ) : ℕ :=
  if p ^ K ∣ n then K else n.factorization p

private lemma truncVal_eq_min {p K n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    truncVal p K n = min (n.factorization p) K := by
  unfold truncVal
  by_cases h : p ^ K ∣ n
  · simp only [h, ↓reduceIte]
    have hle : K ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h
    exact (min_eq_right hle).symm
  · simp only [h, ↓reduceIte]
    have hlt : n.factorization p < K := by
      by_contra hge
      push Not at hge
      exact h ((hp.pow_dvd_iff_le_factorization hn).mpr hge)
    exact (min_eq_left (le_of_lt hlt)).symm

private lemma truncVal_mod {p K n : ℕ} (hp : p.Prime) :
    truncVal p K n = truncVal p K (n % p ^ K) := by
  unfold truncVal
  have hdvd_iff : (p ^ K ∣ n) ↔ (p ^ K ∣ n % p ^ K) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  by_cases h : p ^ K ∣ n
  · simp [h, hdvd_iff.mp h]
  · have h' : ¬ p ^ K ∣ n % p ^ K := fun hm => h (hdvd_iff.mpr hm)
    simp only [h, h', ↓reduceIte]
    have hne : n ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
    have hmod_ne : n % p ^ K ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
    have hlt1 : n.factorization p < K := by
      by_contra hge; push Not at hge
      exact h ((hp.pow_dvd_iff_le_factorization hne).mpr hge)
    have hlt2 : (n % p ^ K).factorization p < K := by
      by_contra hge; push Not at hge
      exact h' ((hp.pow_dvd_iff_le_factorization hmod_ne).mpr hge)
    -- For every j ≤ K, p^j ∣ n ↔ p^j ∣ n % p^K
    have hj_iff : ∀ j ≤ K, (p ^ j ∣ n) ↔ (p ^ j ∣ n % p ^ K) := by
      intro j hj
      have hjK : p ^ j ∣ p ^ K := pow_dvd_pow p hj
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd n hjK]
    apply le_antisymm
    · rw [← hp.pow_dvd_iff_le_factorization hmod_ne]
      exact (hj_iff _ (le_of_lt hlt1)).mp ((hp.pow_dvd_iff_le_factorization hne).mpr le_rfl)
    · rw [← hp.pow_dvd_iff_le_factorization hne]
      exact (hj_iff _ (le_of_lt hlt2)).mpr ((hp.pow_dvd_iff_le_factorization hmod_ne).mpr le_rfl)

/-- Exact local average of `z ^ (truncVal p K x)` over `x ∈ range (p ^ K)`:
`(1 / p^K) ∑_{x < p^K} z^{ν_{p,K}(x)} = 1 + ((z - 1) / p) ∑_{j=0}^{K-1} (z / p)^j`. -/
private lemma avg_pow_truncVal {p K : ℕ} (hp : p.Prime) (_hK : 1 ≤ K) (z : ℝ) :
    (∑ x ∈ Finset.range (p ^ K), z ^ truncVal p K x) / ((p ^ K : ℕ) : ℝ) =
      1 + ((z - 1) / (p : ℝ)) * ∑ j ∈ Finset.range K, (z / (p : ℝ)) ^ j := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpK_pos : (0 : ℝ) < (p ^ K : ℕ) := by exact_mod_cast pow_pos hp.pos K
  -- Partition range (p^K) by value j = truncVal p K x ∈ [0, K]
  have hpart : ∑ x ∈ Finset.range (p ^ K), z ^ truncVal p K x =
      z ^ K + ∑ j ∈ Finset.range K,
        (((p ^ (K - j) - p ^ (K - j - 1) : ℕ) : ℝ) * z ^ j) := by
    have hsplit : Finset.range (p ^ K) = insert 0 (Finset.Ico 1 (p ^ K)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have : 0 < p ^ K := pow_pos hp.pos K
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : truncVal p K 0 = K := by simp [truncVal]
    rw [h0]
    congr 1
    -- Fiber sum over j ∈ range K
    have hfib : ∑ x ∈ Finset.Ico 1 (p ^ K), z ^ truncVal p K x =
        ∑ j ∈ Finset.range K,
          ∑ _x ∈ (Finset.Ico 1 (p ^ K)).filter (fun x => truncVal p K x = j), z ^ j := by
      symm
      calc ∑ j ∈ Finset.range K,
              ∑ _x ∈ (Finset.Ico 1 (p ^ K)).filter (fun x => truncVal p K x = j), z ^ j
          = ∑ j ∈ Finset.range K,
              ∑ x ∈ (Finset.Ico 1 (p ^ K)).filter (fun x => truncVal p K x = j), z ^ truncVal p K x := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => ?_
            rw [(Finset.mem_filter.mp hx).2]
        _ = ∑ x ∈ Finset.Ico 1 (p ^ K), z ^ truncVal p K x := by
            refine Finset.sum_fiberwise_of_maps_to ?_ _
            intro x hx
            simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
            have hndvd : ¬ p ^ K ∣ x := fun h => by have := Nat.le_of_dvd hx.1 h; omega
            rw [truncVal_eq_min hp (by omega)]
            have hlt : x.factorization p < K := by
              by_contra hge; push Not at hge
              exact hndvd ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hge)
            rw [min_eq_left (le_of_lt hlt)]
            exact hlt
    rw [hfib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count x ∈ Ico 1 (p^K) with truncVal p K x = j: exactly p^(K-j) - p^(K-j-1)
    have hcard : ((Finset.Ico 1 (p ^ K)).filter (fun x => truncVal p K x = j)).card =
        p ^ (K - j) - p ^ (K - j - 1) := by
      -- Those are multiples of p^j in [1, p^K - 1] minus multiples of p^(j+1) in [1, p^K - 1]
      let A := (Finset.Ico 1 (p ^ K)).filter (fun x => p ^ j ∣ x)
      let B := (Finset.Ico 1 (p ^ K)).filter (fun x => p ^ (j + 1) ∣ x)
      have hBA : B ⊆ A := by
        intro x hx
        simp only [A, B, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, dvd_trans (pow_dvd_pow p (Nat.le_succ j)) hx.2⟩
      have hset : (Finset.Ico 1 (p ^ K)).filter (fun x => truncVal p K x = j) = A \ B := by
        ext x
        simp only [A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hval⟩
          have hxne : x ≠ 0 := by omega
          have hndvdK : ¬ p ^ K ∣ x := fun h => by have := Nat.le_of_dvd hx1 h; omega
          rw [truncVal_eq_min hp hxne] at hval
          have hltK : x.factorization p < K := by
            by_contra hge; push Not at hge
            exact hndvdK ((hp.pow_dvd_iff_le_factorization hxne).mpr hge)
          rw [min_eq_left (le_of_lt hltK)] at hval
          refine ⟨⟨⟨hx1, hx2⟩, (hp.pow_dvd_iff_le_factorization hxne).mpr (by omega)⟩, ?_⟩
          rintro ⟨_, hdvd1⟩
          have := (hp.pow_dvd_iff_le_factorization hxne).mp hdvd1
          omega
        · rintro ⟨⟨⟨hx1, hx2⟩, hdvd0⟩, hnot⟩
          have hxne : x ≠ 0 := by omega
          have hndvd1 : ¬ p ^ (j + 1) ∣ x := fun h => hnot ⟨⟨hx1, hx2⟩, h⟩
          have hge : j ≤ x.factorization p := (hp.pow_dvd_iff_le_factorization hxne).mp hdvd0
          have hlt : x.factorization p < j + 1 := by
            by_contra hge1; push Not at hge1
            exact hndvd1 ((hp.pow_dvd_iff_le_factorization hxne).mpr hge1)
          refine ⟨⟨hx1, hx2⟩, ?_⟩
          rw [truncVal_eq_min hp hxne]
          omega
      have hcardA : A.card = p ^ (K - j) - 1 := by
        have hbij : A = (Finset.Ico 1 (p ^ (K - j))).image (fun m => m * p ^ j) := by
          ext x
          simp only [A, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, m, rfl⟩
            refine ⟨m, ⟨?_, ?_⟩, mul_comm m (p ^ j)⟩
            · by_contra hm0; push Not at hm0
              have : m = 0 := by omega
              subst this; simp at hx1
            · have hpow : p ^ K = p ^ j * p ^ (K - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj)]
              rw [hpow] at hx2
              exact lt_of_mul_lt_mul_left hx2 (Nat.zero_le _)
          · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
            have hpow : p ^ K = p ^ (K - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj)]
            refine ⟨⟨Nat.mul_pos hm1 (pow_pos hp.pos j), ?_⟩, dvd_mul_left _ _⟩
            rw [hpow]
            exact Nat.mul_lt_mul_of_pos_right hm2 (pow_pos hp.pos j)
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel₀ (pow_ne_zero j hp.ne_zero) hab),
          Nat.card_Ico]
      have hcardB : B.card = p ^ (K - j - 1) - 1 := by
        have hbij : B = (Finset.Ico 1 (p ^ (K - j - 1))).image (fun m => m * p ^ (j + 1)) := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, m, rfl⟩
            refine ⟨m, ⟨?_, ?_⟩, mul_comm m (p ^ (j + 1))⟩
            · by_contra hm0; push Not at hm0
              have : m = 0 := by omega
              subst this; simp at hx1
            · have hpow : p ^ K = p ^ (j + 1) * p ^ (K - j - 1) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow] at hx2
              exact lt_of_mul_lt_mul_left hx2 (Nat.zero_le _)
          · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
            have hpow : p ^ K = p ^ (K - j - 1) * p ^ (j + 1) := by
              rw [← pow_add]; congr 1; omega
            refine ⟨⟨Nat.mul_pos hm1 (pow_pos hp.pos (j + 1)), ?_⟩, dvd_mul_left _ _⟩
            rw [hpow]
            exact Nat.mul_lt_mul_of_pos_right hm2 (pow_pos hp.pos (j + 1))
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel₀ (pow_ne_zero (j + 1) hp.ne_zero) hab),
          Nat.card_Ico]
      rw [hset, Finset.card_sdiff_of_subset hBA, hcardA, hcardB]
      have h1 : 1 ≤ p ^ (K - j - 1) := Nat.one_le_pow _ _ hp.pos
      have h2 : p ^ (K - j - 1) ≤ p ^ (K - j) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    exact_mod_cast hcard
  rw [hpart, add_div, Finset.sum_div]
  -- Simplify each term: (p^(K-j) - p^(K-j-1)) * z^j / p^K = (1 - 1/p) * (z/p)^j
  have hterm : ∀ j ∈ Finset.range K,
      (((p ^ (K - j) - p ^ (K - j - 1) : ℕ) : ℝ) * z ^ j) / ((p ^ K : ℕ) : ℝ) =
        (1 - 1 / (p : ℝ)) * (z / (p : ℝ)) ^ j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have hle : p ^ (K - j - 1) ≤ p ^ (K - j) := Nat.pow_le_pow_right hp.pos (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    have hK1 : (p : ℝ) ^ K = (p : ℝ) ^ (K - j) * (p : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj)]
    have hK2 : (p : ℝ) ^ (K - j) = (p : ℝ) ^ (K - j - 1) * (p : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    rw [hK1, hK2, div_pow]
    have hne1 : (p : ℝ) ^ (K - j - 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
    have hne2 : (p : ℝ) ^ j ≠ 0 := pow_ne_zero _ hp_pos.ne'
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Algebraic identity: (z/p)^K + (1 - 1/p) ∑_{j=0}^{K-1} (z/p)^j = 1 + ((z - 1)/p) ∑_{j=0}^{K-1} (z/p)^j
  have htele : (z / (p : ℝ)) ^ K - 1 =
      (z / (p : ℝ) - 1) * ∑ j ∈ Finset.range K, (z / (p : ℝ)) ^ j := by
    have := geom_sum_mul (z / (p : ℝ)) K
    linarith
  have hpowK : z ^ K / ((p ^ K : ℕ) : ℝ) = (z / (p : ℝ)) ^ K := by
    rw [Nat.cast_pow, div_pow]
  rw [hpowK]
  have halg : (z - 1) / (p : ℝ) = (z / (p : ℝ) - 1) + (1 - 1 / (p : ℝ)) := by
    field_simp; ring
  rw [halg, add_mul]
  linarith

/-- Truncated total prime-factor count over primes `p ≤ t`. -/
private def omegaTrunc (t K n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.Icc 1 t).filter Nat.Prime, truncVal p K n

/-- CRT moment upper bound for `z = 5/4` (`> 1`):
`(1/Q) ∑_{n ∈ Icc 1 Q} (5/4)^{Ω_t^{(K)}(n)} ≤ 3 * exp 3 * exp ((1/4) ∑_{p ≤ t} 1/p)`. -/
private lemma avg_pow_omegaTrunc_upper {t K : ℕ} (hK : 1 ≤ K) :
    let P := (Finset.Icc 1 t).filter Nat.Prime
    let Q := ∏ p ∈ P, p ^ K
    (∑ n ∈ Finset.Icc 1 Q, ((5 : ℝ) / 4) ^ omegaTrunc t K n) / (Q : ℝ) ≤
      3 * Real.exp 3 * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
  intro P Q
  have hQ_cast : (Q : ℝ) = ∏ p ∈ P, ((p ^ K : ℕ) : ℝ) := by simp [Q, Nat.cast_prod]
  have hpow_prod : ∀ n, ((5 : ℝ) / 4) ^ omegaTrunc t K n =
      ∏ p ∈ P, ((5 : ℝ) / 4) ^ truncVal p K n := by
    intro n; unfold omegaTrunc; rw [Finset.prod_pow_eq_pow_sum]
  have hcrt := sum_Icc_prod_coprime P (fun p => p ^ K)
    (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos K)
    (fun p hp q hq hpq =>
      (((Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq).pow_left K).pow_right K)
    (fun p n => ((5 : ℝ) / 4) ^ truncVal p K n)
    (fun p hp n => by rw [truncVal_mod (Finset.mem_filter.mp hp).2])
  have havg_eq : (∑ n ∈ Finset.Icc 1 Q, ((5 : ℝ) / 4) ^ omegaTrunc t K n) / (Q : ℝ) =
      ∏ p ∈ P, (∑ x ∈ Finset.range (p ^ K), ((5 : ℝ) / 4) ^ truncVal p K x) / ((p ^ K : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun n _ => hpow_prod n), hcrt, hQ_cast, ← Finset.prod_div_distrib]
  rw [havg_eq]
  -- Bound each prime factor: for p = 2, factor ≤ 3; for p ≥ 3, factor ≤ exp (1/(4p) + 3/p^2)
  have hfac_bound : ∀ p ∈ P,
      (∑ x ∈ Finset.range (p ^ K), ((5 : ℝ) / 4) ^ truncVal p K x) / ((p ^ K : ℕ) : ℝ) ≤
        (if p = 2 then 3 else Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2))) := by
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    rw [avg_pow_truncVal hp' hK ((5 : ℝ) / 4)]
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hr_nonneg : (0 : ℝ) ≤ ((5 : ℝ) / 4) / (p : ℝ) := by positivity
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte]
      have hgeom : ∑ j ∈ Finset.range K, (((5 : ℝ) / 4) / (2 : ℝ)) ^ j ≤ 8 / 3 := by
        have hlt : ((5 : ℝ) / 4) / 2 < 1 := by norm_num
        rw [geom_sum_eq (by norm_num)]
        have hpow_nonneg : (0 : ℝ) ≤ (((5 : ℝ) / 4) / 2) ^ K := by positivity
        have : (((5 : ℝ) / 4) / 2 - 1 : ℝ) = -3 / 8 := by norm_num
        rw [this]
        nlinarith
      norm_num at hgeom ⊢
      nlinarith
    · simp only [hp2, ↓reduceIte]
      have hp3 : 3 ≤ p := by have := hp'.two_le; omega
      have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hgeom : ∑ j ∈ Finset.range K, (((5 : ℝ) / 4) / (p : ℝ)) ^ j ≤ 1 + 3 / (p : ℝ) := by
        have hlt : ((5 : ℝ) / 4) / (p : ℝ) ≤ 5 / 12 := by
          rw [div_le_iff₀ hp_pos]; nlinarith
        have hne : ((5 : ℝ) / 4) / (p : ℝ) ≠ 1 := by linarith
        rw [geom_sum_eq hne]
        have hpow_nonneg : (0 : ℝ) ≤ (((5 : ℝ) / 4) / (p : ℝ)) ^ K := by positivity
        have hden : (0 : ℝ) < 1 - ((5 : ℝ) / 4) / (p : ℝ) := by linarith
        have hstep : ((((5 : ℝ) / 4) / (p : ℝ)) ^ K - 1) / (((5 : ℝ) / 4) / (p : ℝ) - 1) ≤
            1 / (1 - ((5 : ℝ) / 4) / (p : ℝ)) := by
          rw [show ((((5 : ℝ) / 4) / (p : ℝ)) ^ K - 1) / (((5 : ℝ) / 4) / (p : ℝ) - 1) =
            (1 - (((5 : ℝ) / 4) / (p : ℝ)) ^ K) / (1 - ((5 : ℝ) / 4) / (p : ℝ)) by
            have : ((5 : ℝ) / 4) / (p : ℝ) - 1 = -(1 - ((5 : ℝ) / 4) / (p : ℝ)) := by ring
            rw [this, div_neg]; ring]
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        have hstep2 : 1 / (1 - ((5 : ℝ) / 4) / (p : ℝ)) ≤ 1 + 3 / (p : ℝ) := by
          rw [div_le_iff₀ hden]
          have : (1 + 3 / (p : ℝ)) * (1 - ((5 : ℝ) / 4) / (p : ℝ)) - 1 =
              (7 * (p : ℝ) - 15) / (4 * (p : ℝ) ^ 2) := by field_simp; ring
          have hnum : (0 : ℝ) ≤ (7 * (p : ℝ) - 15) / (4 * (p : ℝ) ^ 2) := by
            exact div_nonneg (by linarith) (by positivity)
          linarith
        linarith
      have hlin : 1 + ((5 : ℝ) / 4 - 1) / (p : ℝ) * ∑ j ∈ Finset.range K, (((5 : ℝ) / 4) / (p : ℝ)) ^ j ≤
          1 + ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2)) := by
        have h1 : ((5 : ℝ) / 4 - 1) / (p : ℝ) * ∑ j ∈ Finset.range K, (((5 : ℝ) / 4) / (p : ℝ)) ^ j ≤
            ((5 : ℝ) / 4 - 1) / (p : ℝ) * (1 + 3 / (p : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
        have h2 : ((5 : ℝ) / 4 - 1) / (p : ℝ) * (1 + 3 / (p : ℝ)) =
            (1 : ℝ) / (4 * p) + (3 : ℝ) / (4 * (p : ℝ) ^ 2) := by field_simp; ring
        have h3 : (3 : ℝ) / (4 * (p : ℝ) ^ 2) ≤ 3 / ((p : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      exact le_trans hlin (by linarith [Real.add_one_le_exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2))])
  have hprod_le : ∏ p ∈ P, (∑ x ∈ Finset.range (p ^ K), ((5 : ℝ) / 4) ^ truncVal p K x) / ((p ^ K : ℕ) : ℝ) ≤
      ∏ p ∈ P, (if p = 2 then (3 : ℝ) else Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2))) := by
    refine prod_le_prod_nonneg P _ _ (fun p hp => ?_) hfac_bound
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  -- Bound ∏_{p ∈ P} (if p = 2 then 3 else exp (1/(4p) + 3/p^2)) ≤ 3 * exp 3 * exp ((1/4) ∑_{p ∈ P} 1/p)
  have hprod_bound : ∏ p ∈ P, (if p = 2 then (3 : ℝ) else Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2))) ≤
      3 * Real.exp 3 * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
    have hsplit : ∏ p ∈ P, (if p = 2 then (3 : ℝ) else Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2))) ≤
        3 * ∏ p ∈ P.erase 2, Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2)) := by
      by_cases h2 : 2 ∈ P
      · rw [← Finset.mul_prod_erase P _ h2]
        simp only [↓reduceIte]
        refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun p hp => ?_)) (by norm_num)
        have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
        simp [hne]
      · have heq : P.erase 2 = P := Finset.erase_eq_of_notMem h2
        rw [heq]
        have hprod_eq : ∏ p ∈ P, (if p = 2 then (3 : ℝ) else Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2))) =
            ∏ p ∈ P, Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2)) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
          simp [hne]
        rw [hprod_eq]
        have hpos : 0 ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2)) :=
          Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
        linarith
    have hsum_sq : ∑ p ∈ P.erase 2, (3 : ℝ) / ((p : ℝ) ^ 2) ≤ 3 := by
      have hsub : P.erase 2 ⊆ Finset.Icc 2 t := by
        intro p hp
        have hpP := Finset.mem_of_mem_erase hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hpP ⊢
        exact ⟨hpP.2.two_le, hpP.1.2⟩
      calc ∑ p ∈ P.erase 2, (3 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc 2 t, (3 : ℝ) / ((k : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ k ∈ Finset.Icc 2 t, 3 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne', hcast]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by nlinarith)]
            nlinarith
        _ = 3 * ∑ k ∈ Finset.Icc 2 t, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ 3 * 1 := by
            gcongr
            by_cases ht1 : t < 2
            · have : Finset.Icc 2 t = ∅ := by ext x; simp; omega
              rw [this]; simp
            · push Not at ht1
              have htele : ∀ r : ℕ, 1 ≤ r →
                  ∑ k ∈ Finset.Icc 2 r, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 - 1 / (r : ℝ) := by
                intro r hr
                induction r with
                | zero => omega
                | succ s ihs =>
                  by_cases hs : s = 0
                  · subst hs; simp
                  · rw [Finset.sum_Icc_succ_top (by omega), ihs (by omega)]
                    simp only [Nat.add_sub_cancel]; ring
              rw [htele t (by omega)]
              have : 0 ≤ 1 / (t : ℝ) := by positivity
              linarith
        _ = 3 := by ring
    have hsum_inv : ∑ p ∈ P.erase 2, (1 : ℝ) / (4 * p) ≤ (1 / 4 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p := by
      have h1 : ∑ p ∈ P.erase 2, (1 : ℝ) / (4 * p) = (1 / 4 : ℝ) * ∑ p ∈ P.erase 2, (1 : ℝ) / p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 2 P) fun _ _ _ => by positivity)
        (by norm_num)
    calc ∏ p ∈ P, (if p = 2 then (3 : ℝ) else Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2)))
        ≤ 3 * ∏ p ∈ P.erase 2, Real.exp ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2)) := hsplit
      _ = 3 * Real.exp (∑ p ∈ P.erase 2, ((1 : ℝ) / (4 * p) + 3 / ((p : ℝ) ^ 2))) := by
          rw [Real.exp_sum]
      _ = 3 * Real.exp ((∑ p ∈ P.erase 2, (1 : ℝ) / (4 * p)) + ∑ p ∈ P.erase 2, (3 : ℝ) / ((p : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib]
      _ ≤ 3 * Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) + 3) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = 3 * Real.exp 3 * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
          rw [Real.exp_add]; ring
  exact le_trans hprod_le hprod_bound

/-- CRT moment upper bound for `z = 1/2` (`< 1`):
`(1/Q) ∑_{n ∈ Icc 1 Q} (1/2)^{Ω_t^{(K)}(n)} ≤ exp (-(1/2) ∑_{p ≤ t} 1/p)`. -/
private lemma avg_pow_omegaTrunc_lower {t K : ℕ} (hK : 1 ≤ K) :
    let P := (Finset.Icc 1 t).filter Nat.Prime
    let Q := ∏ p ∈ P, p ^ K
    (∑ n ∈ Finset.Icc 1 Q, ((1 : ℝ) / 2) ^ omegaTrunc t K n) / (Q : ℝ) ≤
      Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
  intro P Q
  have hQ_cast : (Q : ℝ) = ∏ p ∈ P, ((p ^ K : ℕ) : ℝ) := by simp [Q, Nat.cast_prod]
  have hpow_prod : ∀ n, ((1 : ℝ) / 2) ^ omegaTrunc t K n =
      ∏ p ∈ P, ((1 : ℝ) / 2) ^ truncVal p K n := by
    intro n; unfold omegaTrunc; rw [Finset.prod_pow_eq_pow_sum]
  have hcrt := sum_Icc_prod_coprime P (fun p => p ^ K)
    (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos K)
    (fun p hp q hq hpq =>
      (((Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq).pow_left K).pow_right K)
    (fun p n => ((1 : ℝ) / 2) ^ truncVal p K n)
    (fun p hp n => by rw [truncVal_mod (Finset.mem_filter.mp hp).2])
  have havg_eq : (∑ n ∈ Finset.Icc 1 Q, ((1 : ℝ) / 2) ^ omegaTrunc t K n) / (Q : ℝ) =
      ∏ p ∈ P, (∑ x ∈ Finset.range (p ^ K), ((1 : ℝ) / 2) ^ truncVal p K x) / ((p ^ K : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun n _ => hpow_prod n), hcrt, hQ_cast, ← Finset.prod_div_distrib]
  rw [havg_eq]
  have hfac_le : ∀ p ∈ P,
      (∑ x ∈ Finset.range (p ^ K), ((1 : ℝ) / 2) ^ truncVal p K x) / ((p ^ K : ℕ) : ℝ) ≤
        Real.exp (-(1 / 2 : ℝ) * ((1 : ℝ) / p)) := by
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    rw [avg_pow_truncVal hp' hK ((1 : ℝ) / 2)]
    have h0mem : 0 ∈ Finset.range K := Finset.mem_range.mpr hK
    have hsum_ge1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range K, (((1 : ℝ) / 2) / (p : ℝ)) ^ j := by
      have hsingle := Finset.single_le_sum (f := fun j => (((1 : ℝ) / 2) / (p : ℝ)) ^ j)
        (fun _ _ => by positivity) h0mem
      simpa using hsingle
    have hcoeff_neg : ((1 : ℝ) / 2 - 1) / (p : ℝ) ≤ 0 := by
      have : (0 : ℝ) < p := by exact_mod_cast hp'.pos
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
    have hle1 : 1 + ((1 : ℝ) / 2 - 1) / (p : ℝ) * ∑ j ∈ Finset.range K, (((1 : ℝ) / 2) / (p : ℝ)) ^ j ≤
        1 + ((1 : ℝ) / 2 - 1) / (p : ℝ) * 1 := by
      have := mul_le_mul_of_nonpos_left hsum_ge1 hcoeff_neg
      linarith
    have hle2 : 1 + ((1 : ℝ) / 2 - 1) / (p : ℝ) * 1 = 1 + (-(1 / 2 : ℝ) * ((1 : ℝ) / p)) := by ring
    rw [hle2] at hle1
    exact le_trans hle1 (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) * ((1 : ℝ) / p))])
  calc ∏ p ∈ P, (∑ x ∈ Finset.range (p ^ K), ((1 : ℝ) / 2) ^ truncVal p K x) / ((p ^ K : ℕ) : ℝ)
      ≤ ∏ p ∈ P, Real.exp (-(1 / 2 : ℝ) * ((1 : ℝ) / p)) :=
        prod_le_prod_nonneg P _ _ (fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hfac_le
    _ = Real.exp (∑ p ∈ P, -(1 / 2 : ℝ) * ((1 : ℝ) / p)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by rw [← Finset.mul_sum]

/-- Total number of prime factors with multiplicity `Ω(n)`. -/
private def bigOmega (n : ℕ) : ℕ :=
  n.factorization.sum fun _ k => k

private lemma bigOmega_one : bigOmega 1 = 0 := by simp [bigOmega]

private lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

private lemma bigOmega_prime_pow {p k : ℕ} (hp : p.Prime) : bigOmega (p ^ k) = k := by
  unfold bigOmega
  rw [hp.factorization_pow, Finsupp.sum_single_index rfl]

/-- Elementary Wirsing-Chebyshev upper bound:
`∑_{d ≤ t} (1/2)^{Ω(d)} ≤ (6 * exp 22 + 1) * t * (log t)^{-1/2}` for `t ≥ 3`. -/
private lemma sum_half_pow_bigOmega_le {t : ℕ} (ht : 3 ≤ t) :
    ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d ≤
      (12 * Real.exp 22 + 1) * (t : ℝ) * (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlog_pos : (0 : ℝ) < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  set P := (Finset.Icc 1 t).filter Nat.Prime
  -- Step 1: Euler product bound ∑_{m ≤ t} (1/2)^{Ω(m)} / m ≤ ∏_{p ∈ P} 1 / (1 - 1/(2p))
  have heuler : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ m ∈ (Finset.Icc 1 t).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ S),
        ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ) ≤
        ∏ p ∈ S, (1 / (1 - (1 : ℝ) / (2 * p))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      have hfilt : (Finset.Icc 1 t).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ (∅ : Finset ℕ)) = {1} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, imp_false, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hm1, _⟩, hnone⟩
          by_contra hmne
          obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hmne
          exact hnone p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩)
        · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, fun p hp => by simp at hp⟩
      rw [hfilt]; simp [bigOmega_one]
    | insert p S hpS ih =>
      have hp : p.Prime := hS p (Finset.mem_insert_self p S)
      have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hpS]
      set SmoothNew := (Finset.Icc 1 t).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ insert p S)
      set SmoothOld := (Finset.Icc 1 t).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ S)
      -- Map m ∈ SmoothNew to (m.factorization p, m / p^(m.factorization p)) ∈ range (t+1) × SmoothOld
      have hinj : ∑ m ∈ SmoothNew, ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ) ≤
          ∑ x ∈ Finset.range (t + 1) ×ˢ SmoothOld,
            (((1 : ℝ) / (2 * p)) ^ x.1) * (((1 : ℝ) / 2) ^ bigOmega x.2 / (x.2 : ℝ)) := by
        let φ : ℕ → ℕ × ℕ := fun m => (m.factorization p, m / p ^ (m.factorization p))
        have hmaps : ∀ m ∈ SmoothNew, φ m ∈ Finset.range (t + 1) ×ˢ SmoothOld := by
          intro m hm
          simp only [SmoothNew, SmoothOld, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
            Finset.mem_range, φ] at hm ⊢
          have hmne : m ≠ 0 := by omega
          have hpdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
          have hm'_pos : 1 ≤ m / p ^ m.factorization p :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) (pow_pos hp.pos _)
          have hm'_le : m / p ^ m.factorization p ≤ t := le_trans (Nat.div_le_self _ _) hm.1.2
          have hfac_lt : m.factorization p < t + 1 := by
            have h1 : m.factorization p < 2 ^ m.factorization p := Nat.lt_two_pow_self
            have h2 : 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
            have h3 : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) hpdvd
            omega
          refine ⟨hfac_lt, ⟨hm'_pos, hm'_le⟩, fun q hq => ?_⟩
          have hq' := Nat.prime_of_mem_primeFactors hq
          have hqdvd := Nat.dvd_of_mem_primeFactors hq
          have hqm : q ∣ m := dvd_trans hqdvd (Nat.div_dvd_of_dvd hpdvd)
          have hqmem := hm.2 q (Nat.mem_primeFactors.mpr ⟨hq', hqm, hmne⟩)
          rcases Finset.mem_insert.mp hqmem with hqp | hqS
          · exfalso
            rw [hqp] at hqdvd
            have hmul : p ^ m.factorization p * (m / p ^ m.factorization p) = m :=
              Nat.mul_div_cancel' hpdvd
            have hpow1 : p ^ (m.factorization p + 1) ∣ m := by
              rw [pow_succ]
              conv_rhs => rw [← hmul]
              exact mul_dvd_mul_left (p ^ m.factorization p) hqdvd
            have := (hp.pow_dvd_iff_le_factorization hmne).mp hpow1
            omega
          · exact hqS
        have hφ_inj : Set.InjOn φ SmoothNew := by
          intro m₁ hm₁ m₂ hm₂ heq
          simp only [φ, Prod.mk.injEq] at heq
          have h1 := Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)
          have h2 := Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)
          rw [← h1, ← h2, heq.2, heq.1]
        have hφ_val : ∀ m ∈ SmoothNew,
            ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ) =
              (((1 : ℝ) / (2 * p)) ^ (φ m).1) * (((1 : ℝ) / 2) ^ bigOmega (φ m).2 / ((φ m).2 : ℝ)) := by
          intro m hm
          simp only [SmoothNew, Finset.mem_filter, Finset.mem_Icc] at hm
          have hpdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
          have hmul : p ^ m.factorization p * (m / p ^ m.factorization p) = m :=
            Nat.mul_div_cancel' hpdvd
          have hne1 : p ^ m.factorization p ≠ 0 := pow_ne_zero _ hp.ne_zero
          have hne2 : m / p ^ m.factorization p ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at hmul; omega
          have hΩ : bigOmega m = m.factorization p + bigOmega (m / p ^ m.factorization p) := by
            conv_lhs => rw [← hmul]
            rw [bigOmega_mul hne1 hne2, bigOmega_prime_pow hp]
          have hmulR : (m : ℝ) = (p : ℝ) ^ m.factorization p * ((m / p ^ m.factorization p : ℕ) : ℝ) := by
            exact_mod_cast hmul.symm
          dsimp only [φ]
          rw [hΩ, pow_add, hmulR]
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
          have hm2_pos : (0 : ℝ) < (m / p ^ m.factorization p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hne2
          have hpow_eq : ((1 : ℝ) / 2) ^ m.factorization p =
              (p : ℝ) ^ m.factorization p * ((1 : ℝ) / (2 * p)) ^ m.factorization p := by
            rw [← mul_pow]; congr 1; field_simp
          rw [hpow_eq]; field_simp
        calc ∑ m ∈ SmoothNew, ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ)
            = ∑ m ∈ SmoothNew, (((1 : ℝ) / (2 * p)) ^ (φ m).1) * (((1 : ℝ) / 2) ^ bigOmega (φ m).2 / ((φ m).2 : ℝ)) :=
              Finset.sum_congr rfl hφ_val
          _ = ∑ x ∈ SmoothNew.image φ, (((1 : ℝ) / (2 * p)) ^ x.1) * (((1 : ℝ) / 2) ^ bigOmega x.2 / (x.2 : ℝ)) :=
              (Finset.sum_image (f := fun x : ℕ × ℕ => (((1 : ℝ) / (2 * p)) ^ x.1) * (((1 : ℝ) / 2) ^ bigOmega x.2 / (x.2 : ℝ))) hφ_inj).symm
          _ ≤ ∑ x ∈ Finset.range (t + 1) ×ˢ SmoothOld,
                (((1 : ℝ) / (2 * p)) ^ x.1) * (((1 : ℝ) / 2) ^ bigOmega x.2 / (x.2 : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro x hx
              rw [Finset.mem_image] at hx
              obtain ⟨m, hm, rfl⟩ := hx
              exact hmaps m hm
      simp only [Finset.sum_product] at hinj
      rw [← Finset.sum_mul_sum] at hinj
      have hgeom : ∑ a ∈ Finset.range (t + 1), ((1 : ℝ) / (2 * p)) ^ a ≤ 1 / (1 - (1 : ℝ) / (2 * p)) := by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hr_lt : (1 : ℝ) / (2 * p) < 1 := by rw [div_lt_one (by positivity)]; linarith
        rw [geom_sum_eq hr_lt.ne]
        have hden : 0 < 1 - (1 : ℝ) / (2 * p) := by linarith
        rw [show (((1 : ℝ) / (2 * p)) ^ (t + 1) - 1) / ((1 : ℝ) / (2 * p) - 1) =
          (1 - ((1 : ℝ) / (2 * p)) ^ (t + 1)) / (1 - (1 : ℝ) / (2 * p)) by
          have : (1 : ℝ) / (2 * p) - 1 = -(1 - (1 : ℝ) / (2 * p)) := by ring
          rw [this, div_neg]; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 * p)) (t + 1)]) hden.le
      have hih := ih hS'
      have hnonneg1 : 0 ≤ ∑ m ∈ SmoothOld, ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hnonneg2 : 0 ≤ 1 / (1 - (1 : ℝ) / (2 * p)) := by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have : (1 : ℝ) / (2 * p) < 1 := by rw [div_lt_one (by positivity)]; linarith
        exact div_nonneg zero_le_one (by linarith)
      exact le_trans hinj (mul_le_mul hgeom hih hnonneg1 hnonneg2)
  have hsum_rec : ∑ m ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ) ≤
      Real.exp 22 * (Real.log (t : ℝ)) ^ ((1 / 2 : ℝ)) := by
    have hall : (Finset.Icc 1 t).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ P) = Finset.Icc 1 t := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, P, and_iff_left_iff_imp]
      intro ⟨hm1, hm2⟩ p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hle : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨⟨hp'.one_le, le_trans hle hm2⟩, hp'⟩
    have h1 := heuler P (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [hall] at h1
    -- Bound ∏_{p ∈ P} 1 / (1 - 1/(2p)) ≤ exp (∑ (1/(2p) + 1/p^2)) ≤ exp 22 * (log t)^(1/2)
    have h2 : ∏ p ∈ P, (1 / (1 - (1 : ℝ) / (2 * p))) ≤
        ∏ p ∈ P, Real.exp ((1 : ℝ) / (2 * p) + 1 / ((p : ℝ) ^ 2)) := by
      refine prod_le_prod_nonneg P _ _ (fun p hp => ?_) (fun p hp => ?_)
      · have hp' : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have : (1 : ℝ) / (2 * p) < 1 := by rw [div_lt_one (by positivity)]; linarith
        exact div_nonneg zero_le_one (by linarith)
      · have hp' : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have hden : 0 < 1 - (1 : ℝ) / (2 * p) := by
          have : (1 : ℝ) / (2 * p) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        have hstep : 1 / (1 - (1 : ℝ) / (2 * p)) ≤ 1 + (1 : ℝ) / (2 * p) + 1 / ((p : ℝ) ^ 2) := by
          rw [div_le_iff₀ hden]
          have heq : (1 + (1 : ℝ) / (2 * p) + 1 / ((p : ℝ) ^ 2)) * (1 - (1 : ℝ) / (2 * p)) - 1 =
              (3 * (p : ℝ) - 2) / (4 * (p : ℝ) ^ 3) := by field_simp; ring
          have hnn : 0 ≤ (3 * (p : ℝ) - 2) / (4 * (p : ℝ) ^ 3) :=
            div_nonneg (by linarith) (by positivity)
          linarith
        exact le_trans hstep (by linarith [Real.add_one_le_exp ((1 : ℝ) / (2 * p) + 1 / ((p : ℝ) ^ 2))])
    have hsq : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 := by
      have hsub : P ⊆ Finset.Icc 2 t := fun p hp => by
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.2.two_le, hp.1.2⟩
      calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc 2 t, (1 : ℝ) / ((k : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ k ∈ Finset.Icc 2 t, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne', hcast]
            rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
            nlinarith
        _ ≤ 1 := by
            have htele : ∀ r : ℕ, 1 ≤ r →
                ∑ k ∈ Finset.Icc 2 r, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 - 1 / (r : ℝ) := by
              intro r hr
              induction r with
              | zero => omega
              | succ s ihs =>
                by_cases hs : s = 0
                · subst hs; simp
                · rw [Finset.sum_Icc_succ_top (by omega), ihs (by omega)]
                  simp only [Nat.add_sub_cancel]; ring
            rw [htele t (by omega)]
            have : 0 ≤ 1 / (t : ℝ) := by positivity
            linarith
        _ ≤ 2 := by norm_num
    have hmert := mertens_second_bound t ht
    rw [abs_le] at hmert
    have hsum_half : ∑ p ∈ P, (1 : ℝ) / (2 * p) ≤ (1 / 2 : ℝ) * Real.log (Real.log (t : ℝ)) + 20 := by
      have : ∑ p ∈ P, (1 : ℝ) / (2 * p) = (1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [this]; linarith
    calc ∑ m ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ)
        ≤ ∏ p ∈ P, (1 / (1 - (1 : ℝ) / (2 * p))) := h1
      _ ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / (2 * p) + 1 / ((p : ℝ) ^ 2)) := h2
      _ = Real.exp ((∑ p ∈ P, (1 : ℝ) / (2 * p)) + ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
          rw [← Real.exp_sum, Finset.sum_add_distrib]
      _ ≤ Real.exp (22 + (1 / 2 : ℝ) * Real.log (Real.log (t : ℝ))) := by
          apply Real.exp_le_exp.mpr; linarith
      _ = Real.exp 22 * (Real.log (t : ℝ)) ^ ((1 / 2 : ℝ)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hlog_pos]; ring_nf
  -- Step 2: ∑_{d ≤ t} (1/2)^{Ω(d)} log d ≤ 6 * t * ∑_{m ≤ t} (1/2)^{Ω(m)} / m
  have hlog_sum : ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ) ≤
      6 * (t : ℝ) * ∑ m ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ) := by
    have hvM : ∀ d ∈ Finset.Icc 1 t, Real.log (d : ℝ) =
        ∑ k ∈ d.divisors, ArithmeticFunction.vonMangoldt k := fun d _ =>
      (ArithmeticFunction.vonMangoldt_sum).symm
    have hrew : ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ) =
        ∑ m ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega m *
          ∑ k ∈ Finset.Icc 1 (t / m), ((1 : ℝ) / 2) ^ bigOmega k * ArithmeticFunction.vonMangoldt k := by
      -- Both sides equal ∑_{(m, k) : m ≥ 1, k ≥ 1, m * k ≤ t} (1/2)^{Ω(m*k)} * Λ(k)
      have hL : ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ) =
          ∑ p ∈ (Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter (fun p => p.1 * p.2 ≤ t),
            ((1 : ℝ) / 2) ^ bigOmega (p.1 * p.2) * ArithmeticFunction.vonMangoldt p.2 := by
        rw [Finset.sum_congr rfl (fun d hd => by rw [hvM d hd, Finset.mul_sum])]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => (x.1 / x.2, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have hk_pos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
          have hq_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2.1) hk_pos
          have hmul : x.1 / x.2 * x.2 = x.1 := Nat.div_mul_cancel hx.2.1
          exact ⟨⟨⟨hq_pos, le_trans (Nat.div_le_self _ _) hx.1.2⟩,
            ⟨hk_pos, le_trans (Nat.le_of_dvd (by omega) hx.2.1) hx.1.2⟩⟩, by rw [hmul]; exact hx.1.2⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
          simp only [Prod.mk.injEq] at heq
          have h1 : x₁.1 = x₂.1 := by
            rw [← Nat.div_mul_cancel hx₁.2.1, ← Nat.div_mul_cancel hx₂.2.1, heq.1, heq.2]
          exact Sigma.ext h1 (heq_of_eq heq.2)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          refine ⟨⟨p.1 * p.2, p.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩, dvd_mul_left p.2 p.1,
              mul_ne_zero (by omega) (by omega)⟩
          · exact Prod.ext (Nat.mul_div_cancel p.1 (by omega : 0 < p.2)) rfl
        · intro x hx
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
          rw [Nat.div_mul_cancel hx.2.1]
      rw [hL]
      have hR : ∑ m ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega m *
            ∑ k ∈ Finset.Icc 1 (t / m), ((1 : ℝ) / 2) ^ bigOmega k * ArithmeticFunction.vonMangoldt k =
          ∑ p ∈ (Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter (fun p => p.1 * p.2 ≤ t),
            ((1 : ℝ) / 2) ^ bigOmega (p.1 * p.2) * ArithmeticFunction.vonMangoldt p.2 := by
        have hstep : ∀ m ∈ Finset.Icc 1 t,
            ((1 : ℝ) / 2) ^ bigOmega m *
              ∑ k ∈ Finset.Icc 1 (t / m), ((1 : ℝ) / 2) ^ bigOmega k * ArithmeticFunction.vonMangoldt k =
            ∑ k ∈ (Finset.Icc 1 t).filter (fun k => m * k ≤ t),
              ((1 : ℝ) / 2) ^ bigOmega (m * k) * ArithmeticFunction.vonMangoldt k := by
          intro m hm
          simp only [Finset.mem_Icc] at hm
          rw [Finset.mul_sum]
          have hset : Finset.Icc 1 (t / m) = (Finset.Icc 1 t).filter (fun k => m * k ≤ t) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_filter]
            constructor
            · rintro ⟨hk1, hk2⟩
              have hmk : m * k ≤ t := by
                calc m * k ≤ m * (t / m) := Nat.mul_le_mul_left m hk2
                  _ ≤ t := Nat.mul_div_le t m
              exact ⟨⟨hk1, le_trans (Nat.le_mul_of_pos_left k (by omega)) hmk⟩, hmk⟩
            · rintro ⟨⟨hk1, _⟩, hmk⟩
              exact ⟨hk1, Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)⟩
          rw [hset]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk
          rw [bigOmega_mul (by omega) (by omega), pow_add]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_filter]
      rw [hR]
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hpsi : ∑ k ∈ Finset.Icc 1 (t / m), ((1 : ℝ) / 2) ^ bigOmega k * ArithmeticFunction.vonMangoldt k ≤
        6 * ((t : ℝ) / m) := by
      have h1 : ∑ k ∈ Finset.Icc 1 (t / m), ((1 : ℝ) / 2) ^ bigOmega k * ArithmeticFunction.vonMangoldt k ≤
          ∑ k ∈ Finset.Icc 1 (t / m), ArithmeticFunction.vonMangoldt k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hle1 : ((1 : ℝ) / 2) ^ bigOmega k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hvnn : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
        nlinarith
      have h2 : ∑ k ∈ Finset.Icc 1 (t / m), ArithmeticFunction.vonMangoldt k = Chebyshev.psi ((t : ℝ) / m) := by
        unfold Chebyshev.psi
        have hfl : ⌊(t : ℝ) / m⌋₊ = t / m := Nat.floor_div_eq_div (K := ℝ) t m
        rw [hfl]
        congr 1
      have h3 := Chebyshev.psi_le_const_mul_self (div_nonneg ht_pos.le hm_pos.le)
      have hlog4 : Real.log (4 : ℝ) + 4 ≤ 6 := by
        have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      calc ∑ k ∈ Finset.Icc 1 (t / m), ((1 : ℝ) / 2) ^ bigOmega k * ArithmeticFunction.vonMangoldt k
          ≤ Chebyshev.psi ((t : ℝ) / m) := by rw [← h2]; exact h1
        _ ≤ (Real.log 4 + 4) * ((t : ℝ) / m) := h3
        _ ≤ 6 * ((t : ℝ) / m) := mul_le_mul_of_nonneg_right hlog4 (div_nonneg ht_pos.le hm_pos.le)
    calc ((1 : ℝ) / 2) ^ bigOmega m *
          ∑ k ∈ Finset.Icc 1 (t / m), ((1 : ℝ) / 2) ^ bigOmega k * ArithmeticFunction.vonMangoldt k
        ≤ ((1 : ℝ) / 2) ^ bigOmega m * (6 * ((t : ℝ) / m)) :=
          mul_le_mul_of_nonneg_left hpsi (by positivity)
      _ = 6 * (t : ℝ) * (((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ)) := by ring
  -- Step 3: Split d ≤ √t and d > √t
  let s := Nat.sqrt t
  have hsplit : ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d =
      (∑ d ∈ Finset.Icc 1 s, ((1 : ℝ) / 2) ^ bigOmega d) +
      (∑ d ∈ Finset.Ioc s t, ((1 : ℝ) / 2) ^ bigOmega d) := by
    have hs_le : s ≤ t := Nat.sqrt_le_self t
    rw [← Finset.sum_union]
    · congr 1
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hsmall : ∑ d ∈ Finset.Icc 1 s, ((1 : ℝ) / 2) ^ bigOmega d ≤ Real.sqrt (t : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 s, ((1 : ℝ) / 2) ^ bigOmega d
        ≤ ∑ _d ∈ Finset.Icc 1 s, (1 : ℝ) := Finset.sum_le_sum fun _ _ => pow_le_one₀ (by norm_num) (by norm_num)
      _ = (s : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Real.sqrt (t : ℝ) := by
          rw [Real.le_sqrt (by positivity) ht_pos.le, sq]
          exact_mod_cast Nat.sqrt_le t
  have hsmall_le : Real.sqrt (t : ℝ) ≤ (t : ℝ) * (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    -- Equivalent to (log t)^{1/2} ≤ √t, i.e., log t ≤ t, which holds since log t ≤ t - 1 < t!
    have hlog_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos ht_pos]
    have hrpow : (Real.log (t : ℝ)) ^ ((1 / 2 : ℝ)) ≤ Real.sqrt (t : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hlog_pos.le hlog_le_t (by norm_num)
    have hpos_rpow : 0 < (Real.log (t : ℝ)) ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos hlog_pos _
    rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpos_rpow]
    calc Real.sqrt (t : ℝ) * (Real.log (t : ℝ)) ^ ((1 / 2 : ℝ))
        ≤ Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) := mul_le_mul_of_nonneg_left hrpow (Real.sqrt_nonneg _)
      _ = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
  have hlarge : ∑ d ∈ Finset.Ioc s t, ((1 : ℝ) / 2) ^ bigOmega d ≤
      (2 / Real.log (t : ℝ)) * ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ) := by
    have hstep1 : ∑ d ∈ Finset.Ioc s t, ((1 : ℝ) / 2) ^ bigOmega d ≤
        (2 / Real.log (t : ℝ)) * ∑ d ∈ Finset.Ioc s t, ((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      simp only [Finset.mem_Ioc] at hd
      have hd_sq : (t : ℝ) < (d : ℝ) ^ 2 := by
        have h1 : t < (s + 1) * (s + 1) := Nat.lt_succ_sqrt t
        have h2 : s + 1 ≤ d := hd.1
        have h3 : t < d * d := lt_of_lt_of_le h1 (Nat.mul_le_mul h2 h2)
        have h4 : (t : ℝ) < (d : ℝ) * (d : ℝ) := by exact_mod_cast h3
        nlinarith
      have hlogd : Real.log (t : ℝ) / 2 ≤ Real.log (d : ℝ) := by
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have h := Real.log_le_log ht_pos (le_of_lt hd_sq)
        rw [Real.log_pow] at h; norm_num at h; linarith
      have hmul : (1 : ℝ) ≤ (2 / Real.log (t : ℝ)) * Real.log (d : ℝ) := by
        rw [mul_comm, ← mul_div_assoc, one_le_div hlog_pos]; linarith
      calc ((1 : ℝ) / 2) ^ bigOmega d
          = ((1 : ℝ) / 2) ^ bigOmega d * 1 := (mul_one _).symm
        _ ≤ ((1 : ℝ) / 2) ^ bigOmega d * ((2 / Real.log (t : ℝ)) * Real.log (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 / Real.log (t : ℝ)) * (((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ)) := by ring
    have hstep2 : ∑ d ∈ Finset.Ioc s t, ((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d hd _ => ?_)
      · intro d hd; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢; omega
      · simp only [Finset.mem_Icc] at hd
        exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hd.1))
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
  have hlarge_bound : ∑ d ∈ Finset.Ioc s t, ((1 : ℝ) / 2) ^ bigOmega d ≤
      (12 * Real.exp 22) * (t : ℝ) * (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hpow_comb : (Real.log (t : ℝ)) ^ ((1 / 2 : ℝ)) / Real.log (t : ℝ) =
        (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log (t : ℝ))]
      rw [← Real.rpow_sub hlog_pos]
      norm_num
    calc ∑ d ∈ Finset.Ioc s t, ((1 : ℝ) / 2) ^ bigOmega d
        ≤ (2 / Real.log (t : ℝ)) * ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d * Real.log (d : ℝ) := hlarge
      _ ≤ (2 / Real.log (t : ℝ)) * (6 * (t : ℝ) * ∑ m ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega m / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_sum (by positivity)
      _ ≤ (2 / Real.log (t : ℝ)) * (6 * (t : ℝ) * (Real.exp 22 * (Real.log (t : ℝ)) ^ ((1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_rec (by positivity)) (by positivity)
      _ = (12 * Real.exp 22) * (t : ℝ) * ((Real.log (t : ℝ)) ^ ((1 / 2 : ℝ)) / Real.log (t : ℝ)) := by ring
      _ = (12 * Real.exp 22) * (t : ℝ) * (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [hpow_comb]
  linarith

/-- Helper for Case A of the upper bound: elements of `DivisorSumSet t` with no divisor in
`(B, t]` have density at most `(log t)^(-1/100)`. -/
private lemma upper_caseA_bound {t M B : ℕ} {SA : Finset ℕ} (ht_pos : (0 : ℝ) < t)
    (hlog_pos : (0 : ℝ) < Real.log (t : ℝ)) (hM_pos : 0 < M)
    (hd_dvd_M : ∀ d, 1 ≤ d → d ≤ t → d ∣ M)
    (hB_le_t : B ≤ t)
    (hB_le : (B : ℝ) ≤ (t : ℝ) / Real.log (t : ℝ) ^ ((1 : ℝ) / 100))
    (hSA : ∀ n ∈ SA, n ∈ Finset.Icc 1 M ∧ n ∈ DivisorSumSet t ∧ ∀ d ∈ Finset.Icc (B + 1) t, ¬ d ∣ n) :
    (SA.card : ℝ) / (M : ℝ) ≤ Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) := by
  let L : ℝ := Real.log (t : ℝ) ^ ((1 : ℝ) / 100)
  have hL_pos : (0 : ℝ) < L := Real.rpow_pos_of_pos hlog_pos _
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hSA_sub : SA ⊆ Finset.Icc 1 M := fun n hn => (hSA n hn).1
  have hmarkov : (t : ℝ) * (SA.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.Icc 1 B).filter (· ∣ n), (d : ℝ) := by
    have h1 : (t : ℝ) * (SA.card : ℝ) = ∑ _n ∈ SA, (t : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]
    calc ∑ _n ∈ SA, (t : ℝ)
        ≤ ∑ n ∈ SA, ∑ d ∈ (Finset.Icc 1 B).filter (· ∣ n), (d : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨_, hmem, hnodiv⟩ := hSA n hn
          obtain ⟨s, hs, htsum⟩ := hmem
          have hs_sub : s ⊆ (Finset.Icc 1 B).filter (· ∣ n) := by
            intro d hd
            have hd_div := hs hd
            have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
            have hdt : d ≤ t := by
              rw [htsum]; exact Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hd
            have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd_div
            have hdB : d ≤ B := by
              by_contra hgt; push Not at hgt
              exact hnodiv d (Finset.mem_Icc.mpr ⟨by omega, hdt⟩) hdvd
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdB⟩, hdvd⟩
          have hle_nat : t ≤ ∑ d ∈ (Finset.Icc 1 B).filter (· ∣ n), d := by
            rw [htsum]; exact Finset.sum_le_sum_of_subset hs_sub
          rw [← Nat.cast_sum]
          exact_mod_cast hle_nat
      _ ≤ ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.Icc 1 B).filter (· ∣ n), (d : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSA_sub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity
  have hswap : ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.Icc 1 B).filter (· ∣ n), (d : ℝ) =
      (B : ℝ) * (M : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.Icc 1 B).filter (· ∣ n), (d : ℝ) =
        ∑ d ∈ Finset.Icc 1 B, ∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n), (d : ℝ) := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1]
    have hinner : ∀ d ∈ Finset.Icc 1 B,
        ∑ _n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n), (d : ℝ) = (M : ℝ) := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hdM : d ∣ M := hd_dvd_M d hd.1 (le_trans hd.2 hB_le_t)
      have hcard_d : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card = M / d := by
        have hbij : (Finset.Icc 1 M).filter (fun n => d ∣ n) =
            (Finset.Icc 1 (M / d)).image (fun m => m * d) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨hn1, hn2⟩, m, rfl⟩
            refine ⟨m, ⟨?_, ?_⟩, mul_comm m d⟩
            · by_contra hm0; push Not at hm0
              have : m = 0 := by omega
              subst this; simp at hn1
            · rw [Nat.le_div_iff_mul_le (by omega)]; linarith
          · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
            refine ⟨⟨Nat.mul_pos hm1 (by omega), ?_⟩, dvd_mul_left d m⟩
            calc m * d ≤ (M / d) * d := Nat.mul_le_mul_right d hm2
              _ = M := Nat.div_mul_cancel hdM
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel₀ (by omega) hab),
          Nat.card_Icc]
        simp
      rw [Finset.sum_const, hcard_d, nsmul_eq_mul]
      exact_mod_cast Nat.div_mul_cancel hdM
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have hinvL : 1 / L = Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) := by
    dsimp only [L]; rw [Real.rpow_neg hlog_pos.le, one_div]
  rw [← hinvL, div_le_div_iff₀ hM_posR hL_pos]
  have hB_mul : (B : ℝ) * L ≤ (t : ℝ) := (le_div_iff₀ hL_pos).mp hB_le
  have hmul : (t : ℝ) * ((SA.card : ℝ) * L) ≤ (t : ℝ) * (M : ℝ) := by nlinarith
  nlinarith

/-- Helper for Case B1 of the upper bound: integers with `omegaTrunc t K n ≥ K` have density at
most `((15 / 4) * exp 13) * (log t)^(-1/100)`. -/
private lemma upper_caseB1_bound {t M K : ℕ} (ht100 : 100 ≤ t)
    (hlog_ge10 : 10 ≤ Real.log (t : ℝ))
    (hloglog_ge2 : 2 ≤ Real.log (Real.log (t : ℝ)))
    (hK_pos : 1 ≤ K)
    (hK_ge : (5 / 4 : ℝ) * Real.log (Real.log (t : ℝ)) - 1 ≤ (K : ℝ))
    (hM_pos : 0 < M)
    (hQ_dvd_M : (∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, p ^ K) ∣ M) :
    let SB1 := (Finset.Icc 1 M).filter (fun n => K ≤ omegaTrunc t K n)
    (SB1.card : ℝ) / (M : ℝ) ≤ ((15 / 4 : ℝ) * Real.exp 13) * Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) := by
  intro SB1
  set P := (Finset.Icc 1 t).filter Nat.Prime
  let Q : ℕ := ∏ p ∈ P, p ^ K
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos K
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hlog_pos : (0 : ℝ) < Real.log (t : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (t : ℝ) := by linarith
  have hmarkov : ((5 : ℝ) / 4) ^ K * (SB1.card : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 M, ((5 : ℝ) / 4) ^ omegaTrunc t K n := by
    have h1 : ((5 : ℝ) / 4) ^ K * (SB1.card : ℝ) = ∑ _n ∈ SB1, ((5 : ℝ) / 4) ^ K := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]
    calc ∑ _n ∈ SB1, ((5 : ℝ) / 4) ^ K
        ≤ ∑ n ∈ SB1, ((5 : ℝ) / 4) ^ omegaTrunc t K n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hKΩ : K ≤ omegaTrunc t K n := (Finset.mem_filter.mp hn).2
          exact pow_le_pow_right₀ (by norm_num) hKΩ
      _ ≤ ∑ n ∈ Finset.Icc 1 M, ((5 : ℝ) / 4) ^ omegaTrunc t K n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  obtain ⟨R, hMR⟩ := hQ_dvd_M
  have hR_pos : 0 < R := by
    by_contra h0; push Not at h0
    have : R = 0 := by omega
    subst this; simp at hMR; omega
  have hper_Ω : ∀ n, ((5 : ℝ) / 4) ^ omegaTrunc t K n = ((5 : ℝ) / 4) ^ omegaTrunc t K (n % Q) := by
    intro n; congr 1
    unfold omegaTrunc
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hpdvd : p ^ K ∣ Q := Finset.dvd_prod_of_mem (fun q => q ^ K) hp
    rw [truncVal_mod hp', ← Nat.mod_mod_of_dvd n hpdvd, ← truncVal_mod hp']
  have havg_M : (∑ n ∈ Finset.Icc 1 M, ((5 : ℝ) / 4) ^ omegaTrunc t K n) / (M : ℝ) =
      (∑ n ∈ Finset.Icc 1 Q, ((5 : ℝ) / 4) ^ omegaTrunc t K n) / (Q : ℝ) := by
    rw [hMR, sum_Icc_mul_periodic hQ_pos hR_pos _ hper_Ω, Nat.cast_mul,
      mul_comm (Q : ℝ) (R : ℝ), mul_div_mul_left _ _ (by exact_mod_cast hR_pos.ne')]
  have hmoment := avg_pow_omegaTrunc_upper (t := t) hK_pos
  have hdiv_step : (SB1.card : ℝ) / (M : ℝ) ≤
      ((5 : ℝ) / 4) ^ (-(K : ℝ)) * (3 * Real.exp 3 * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) := by
    have h1 : (SB1.card : ℝ) / (M : ℝ) ≤
        (((5 : ℝ) / 4) ^ K)⁻¹ * ((∑ n ∈ Finset.Icc 1 M, ((5 : ℝ) / 4) ^ omegaTrunc t K n) / (M : ℝ)) := by
      rw [inv_mul_eq_div, div_div, div_le_div_iff₀ hM_posR (by positivity)]
      have hring : (SB1.card : ℝ) * ((M : ℝ) * ((5 : ℝ) / 4) ^ K) =
          (((5 : ℝ) / 4) ^ K * (SB1.card : ℝ)) * (M : ℝ) := by ring
      rw [hring]
      exact mul_le_mul_of_nonneg_right hmarkov hM_posR.le
    rw [havg_M] at h1
    have hpow_neg : (((5 : ℝ) / 4) ^ K)⁻¹ = ((5 : ℝ) / 4) ^ (-(K : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hpow_neg] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hmoment (by positivity))
  have hlog54 : (2 : ℝ) / 9 ≤ Real.log ((5 : ℝ) / 4) := by
    have he2 : Real.exp 2 < ((5 : ℝ) / 4) ^ (9 : ℕ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      have hsq : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.7182818286 : ℝ) ^ 2 < ((5 : ℝ) / 4) ^ (9 : ℕ) by norm_num]
    have hlog := Real.log_lt_log (Real.exp_pos 2) he2
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hmert := mertens_second_bound t (by omega)
  rw [abs_le] at hmert
  have hB1_exp : ((5 : ℝ) / 4) ^ (-(K : ℝ)) * (3 * Real.exp 3 * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) ≤
      ((15 / 4 : ℝ) * Real.exp 13) * Real.log (t : ℝ) ^ (-(1 / 36 : ℝ)) := by
    have h1 : ((5 : ℝ) / 4) ^ (-(K : ℝ)) = Real.exp (-(K : ℝ) * Real.log ((5 : ℝ) / 4)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    have h3 : Real.log (t : ℝ) ^ (-(1 / 36 : ℝ)) = Real.exp (-(1 / 36 : ℝ) * Real.log (Real.log (t : ℝ))) := by
      rw [Real.rpow_def_of_pos hlog_pos]; ring_nf
    rw [h1, h3]
    calc Real.exp (-(K : ℝ) * Real.log ((5 : ℝ) / 4)) *
            (3 * Real.exp 3 * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p))
        = 3 * Real.exp (-(K : ℝ) * Real.log ((5 : ℝ) / 4) + 3 + (1 / 4 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
            rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ 3 * Real.exp (Real.log ((5 : ℝ) / 4) + 13 + (-(1 / 36 : ℝ)) * Real.log (Real.log (t : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hlog54_pos : 0 < Real.log ((5 : ℝ) / 4) := by linarith
            have hbound1 : -(K : ℝ) * Real.log ((5 : ℝ) / 4) ≤
                (1 - (5 / 4 : ℝ) * Real.log (Real.log (t : ℝ))) * Real.log ((5 : ℝ) / 4) := by
              nlinarith
            have hbound2 : -((5 / 4 : ℝ) * Real.log (Real.log (t : ℝ))) * Real.log ((5 : ℝ) / 4) ≤
                -((5 / 4 : ℝ) * Real.log (Real.log (t : ℝ))) * (2 / 9) := by
              nlinarith
            linarith
      _ = ((15 / 4 : ℝ) * Real.exp 13) * Real.exp (-(1 / 36 : ℝ) * Real.log (Real.log (t : ℝ))) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hrpow_mono : Real.log (t : ℝ) ^ (-(1 / 36 : ℝ)) ≤ Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  exact le_trans hdiv_step (le_trans hB1_exp (mul_le_mul_of_nonneg_left hrpow_mono (by positivity)))

/-- Helper for Case B2 of the upper bound: integers with `omegaTrunc t K n < K` and a divisor
`d ∈ (B, t]` have density at most `(exp 20 * (12 * exp 22 + 1)) * (log t)^(-1/100)`. -/
private lemma upper_caseB2_bound {t M B K : ℕ} {SB2 : Finset ℕ} (ht100 : 100 ≤ t)
    (hlog_ge10 : 10 ≤ Real.log (t : ℝ))
    (hK_pos : 1 ≤ K)
    (hK_le : (K : ℝ) ≤ (5 / 4 : ℝ) * Real.log (Real.log (t : ℝ)))
    (hB_gt : (t : ℝ) / Real.log (t : ℝ) ^ ((1 : ℝ) / 100) < (B : ℝ) + 1)
    (hM_pos : 0 < M)
    (hdQ_dvd_M : ∀ d ∈ Finset.Icc 1 t, d * (∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, p ^ K) ∣ M)
    (hSB2 : ∀ n ∈ SB2, n ∈ Finset.Icc 1 M ∧ omegaTrunc t K n < K ∧ ∃ d ∈ Finset.Icc (B + 1) t, d ∣ n) :
    (SB2.card : ℝ) / (M : ℝ) ≤
      (Real.exp 20 * (12 * Real.exp 22 + 1)) * Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) := by
  set P := (Finset.Icc 1 t).filter Nat.Prime
  let Q : ℕ := ∏ p ∈ P, p ^ K
  let L : ℝ := Real.log (t : ℝ) ^ ((1 : ℝ) / 100)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlog_pos : (0 : ℝ) < Real.log (t : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (t : ℝ) := by linarith
  have hL_pos : (0 : ℝ) < L := Real.rpow_pos_of_pos hlog_pos _
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos K
  have hQ_posR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hunion : SB2 ⊆ (Finset.Icc (B + 1) t).biUnion fun d =>
      ((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).image (fun m => d * m) := by
    intro n hn
    obtain ⟨hnIcc, hΩlt, d, hd, hdn⟩ := hSB2 n hn
    simp only [Finset.mem_Icc] at hnIcc hd
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    obtain ⟨hn1, hnM⟩ := hnIcc
    obtain ⟨m, rfl⟩ := hdn
    have hd1 : 1 ≤ d := by omega
    have hdt : d ≤ t := hd.2
    have hm1 : 1 ≤ m := by
      by_contra h0; push Not at h0
      have : m = 0 := by omega
      subst this; simp at hn1
    have hm_le : m ≤ M / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    refine ⟨d, hd, m, ⟨⟨hm1, hm_le⟩, ?_⟩, rfl⟩
    have hΩ_add : omegaTrunc t K (d * m) = omegaTrunc t K m + bigOmega d := by
      have hdm_ne : d * m ≠ 0 := mul_ne_zero (by omega) (by omega)
      have hv_lt : ∀ p ∈ P, (d * m).factorization p < K := by
        intro p hp
        have hsingle : truncVal p K (d * m) ≤ omegaTrunc t K (d * m) :=
          Finset.single_le_sum (f := fun q => truncVal q K (d * m)) (fun _ _ => Nat.zero_le _) hp
        rw [truncVal_eq_min (Finset.mem_filter.mp hp).2 hdm_ne] at hsingle
        omega
      have hbig_d : bigOmega d = ∑ p ∈ P, d.factorization p := by
        unfold bigOmega
        rw [Finsupp.sum, Nat.support_factorization]
        refine Finset.sum_subset ?_ (fun p _ hnot => by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hnot)
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hle : p ≤ d := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.one_le, le_trans hle hdt⟩, hp'⟩
      rw [hbig_d]
      unfold omegaTrunc
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have hdm_fac : (d * m).factorization p = d.factorization p + m.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      have hlt := hv_lt p hp
      rw [truncVal_eq_min hp' hdm_ne, truncVal_eq_min hp' (by omega)]
      omega
    omega
  have hcard_B2 : (SB2.card : ℝ) ≤
      ∑ d ∈ Finset.Icc (B + 1) t,
        (((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card : ℝ) := by
    have hnat : SB2.card ≤ ∑ d ∈ Finset.Icc (B + 1) t,
        ((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card := by
      calc SB2.card
          ≤ ((Finset.Icc (B + 1) t).biUnion fun d =>
              ((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).image (fun m => d * m)).card :=
            Finset.card_le_card hunion
        _ ≤ ∑ d ∈ Finset.Icc (B + 1) t,
              (((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).image (fun m => d * m)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Icc (B + 1) t,
              ((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
    exact_mod_cast hnat
  have hper_half : ∀ n, ((1 : ℝ) / 2) ^ omegaTrunc t K n = ((1 : ℝ) / 2) ^ omegaTrunc t K (n % Q) := by
    intro n; congr 1
    unfold omegaTrunc
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hpdvd : p ^ K ∣ Q := Finset.dvd_prod_of_mem (fun q => q ^ K) hp
    rw [truncVal_mod hp', ← Nat.mod_mod_of_dvd n hpdvd, ← truncVal_mod hp']
  have hterm_d : ∀ d ∈ Finset.Icc (B + 1) t,
      (((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card : ℝ) / (M : ℝ) ≤
        ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
          ((L / (t : ℝ)) * ((1 : ℝ) / 2) ^ bigOmega d) := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hdQ : d * Q ∣ M := hdQ_dvd_M d (Finset.mem_Icc.mpr ⟨by omega, hd.2⟩)
    have hdM : d ∣ M := dvd_trans (dvd_mul_right d Q) hdQ
    have hQ_dvd_Md : Q ∣ M / d := by
      obtain ⟨r, hr⟩ := hdQ
      refine ⟨r, ?_⟩
      rw [hr, mul_assoc, Nat.mul_div_cancel_left _ hd_pos]
    obtain ⟨Rd, hMd_eq⟩ := hQ_dvd_Md
    have hMd_pos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hM_pos hdM) hd_pos
    have hRd_pos : 0 < Rd := by
      by_contra h0; push Not at h0
      have : Rd = 0 := by omega
      subst this; simp at hMd_eq
      rcases hMd_eq with rfl | hlt
      · omega
      · exact absurd (Nat.le_of_dvd hM_pos hdM) (not_le.mpr hlt)
    have hrankin : (((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card : ℝ) ≤
        (2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ bigOmega d *
          ∑ m ∈ Finset.Icc 1 (M / d), ((1 : ℝ) / 2) ^ omegaTrunc t K m := by
      have h1 : (((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card : ℝ) =
          ∑ _m ∈ (Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K), (1 : ℝ) := by simp
      rw [h1, Finset.mul_sum]
      calc ∑ _m ∈ (Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K), (1 : ℝ)
          ≤ ∑ m ∈ (Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K),
              ((2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ bigOmega d * ((1 : ℝ) / 2) ^ omegaTrunc t K m) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hlt : omegaTrunc t K m + bigOmega d < K := (Finset.mem_filter.mp hm).2
            have hle : ((1 : ℝ) / 2) ^ K ≤ ((1 : ℝ) / 2) ^ (omegaTrunc t K m + bigOmega d) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hlt)
            have hmul : (2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ K = 1 := by
              rw [← mul_pow]; norm_num
            have hrew : (2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ bigOmega d * ((1 : ℝ) / 2) ^ omegaTrunc t K m =
                (2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ (omegaTrunc t K m + bigOmega d) := by
              rw [pow_add]; ring
            calc (1 : ℝ) = (2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ K := hmul.symm
              _ ≤ (2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ (omegaTrunc t K m + bigOmega d) :=
                  mul_le_mul_of_nonneg_left hle (by positivity)
              _ = (2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ bigOmega d * ((1 : ℝ) / 2) ^ omegaTrunc t K m := hrew.symm
        _ ≤ ∑ m ∈ Finset.Icc 1 (M / d),
              ((2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ bigOmega d * ((1 : ℝ) / 2) ^ omegaTrunc t K m) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hsum_Md : ∑ m ∈ Finset.Icc 1 (M / d), ((1 : ℝ) / 2) ^ omegaTrunc t K m ≤
        ((M / d : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
      have havg := avg_pow_omegaTrunc_lower (t := t) hK_pos
      rw [hMd_eq, sum_Icc_mul_periodic hQ_pos hRd_pos _ hper_half, Nat.cast_mul]
      have h1 : ∑ n ∈ Finset.Icc 1 Q, ((1 : ℝ) / 2) ^ omegaTrunc t K n ≤
          (Q : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
        rw [mul_comm]; exact (div_le_iff₀ hQ_posR).mp havg
      calc (Rd : ℝ) * ∑ n ∈ Finset.Icc 1 Q, ((1 : ℝ) / 2) ^ omegaTrunc t K n
          ≤ (Rd : ℝ) * ((Q : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Q : ℝ) * (Rd : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by ring
    have hMd_div_M : ((M / d : ℕ) : ℝ) / (M : ℝ) = 1 / (d : ℝ) := by
      have h1 : ((M / d : ℕ) : ℝ) * (d : ℝ) = (M : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdM
      field_simp; linarith
    have hd_inv : 1 / (d : ℝ) ≤ L / (t : ℝ) := by
      have hB1 : (t : ℝ) / L < (d : ℝ) := by
        have h2 : (B : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd.1
        linarith
      rw [div_le_div_iff₀ hd_posR ht_pos]
      have := (div_lt_iff₀ hL_pos).mp hB1
      linarith
    calc (((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card : ℝ) / (M : ℝ)
        ≤ ((2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ bigOmega d *
            ∑ m ∈ Finset.Icc 1 (M / d), ((1 : ℝ) / 2) ^ omegaTrunc t K m) / (M : ℝ) :=
          div_le_div_of_nonneg_right hrankin hM_posR.le
      _ ≤ ((2 : ℝ) ^ K * ((1 : ℝ) / 2) ^ bigOmega d *
            (((M / d : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p))) / (M : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Md (by positivity)) hM_posR.le
      _ = ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
            ((((M / d : ℕ) : ℝ) / (M : ℝ)) * ((1 : ℝ) / 2) ^ bigOmega d) := by ring
      _ = ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
            ((1 / (d : ℝ)) * ((1 : ℝ) / 2) ^ bigOmega d) := by rw [hMd_div_M]
      _ ≤ ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
            ((L / (t : ℝ)) * ((1 : ℝ) / 2) ^ bigOmega d) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_inv (by positivity)) (by positivity)
  have hsum_B2 : (SB2.card : ℝ) / (M : ℝ) ≤
      ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
        ((L / (t : ℝ)) * ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d) := by
    calc (SB2.card : ℝ) / (M : ℝ)
        ≤ (∑ d ∈ Finset.Icc (B + 1) t,
            (((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_right hcard_B2 hM_posR.le
      _ = ∑ d ∈ Finset.Icc (B + 1) t,
            (((Finset.Icc 1 (M / d)).filter (fun m => omegaTrunc t K m + bigOmega d < K)).card : ℝ) / (M : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ d ∈ Finset.Icc (B + 1) t,
            ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
              ((L / (t : ℝ)) * ((1 : ℝ) / 2) ^ bigOmega d) :=
          Finset.sum_le_sum hterm_d
      _ = ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
            ((L / (t : ℝ)) * ∑ d ∈ Finset.Icc (B + 1) t, ((1 : ℝ) / 2) ^ bigOmega d) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
            ((L / (t : ℝ)) * ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
  have hlog2_le : Real.log (2 : ℝ) ≤ 7 / 10 := by
    have h2_10 : ((2 : ℝ) ^ (10 : ℕ)) < Real.exp 7 := by
      have he := Real.exp_one_gt_d9
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h7]
      have hpow := pow_lt_pow_left₀ he (by norm_num : (0 : ℝ) ≤ 2.7182818283) (by norm_num : 7 ≠ 0)
      linarith [show ((2 : ℝ) ^ (10 : ℕ)) < (2.7182818283 : ℝ) ^ 7 by norm_num]
    have hlog := Real.log_lt_log (by positivity) h2_10
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have h2K : (2 : ℝ) ^ K ≤ Real.log (t : ℝ) ^ ((7 / 8 : ℝ)) := by
    rw [show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf,
      Real.rpow_def_of_pos hlog_pos]
    apply Real.exp_le_exp.mpr
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    nlinarith
  have hmert := mertens_second_bound t (by omega)
  rw [abs_le] at hmert
  have hexp_half : Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) ≤
      Real.exp 20 * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hlog_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hwirs := sum_half_pow_bigOmega_le (t := t) (by omega)
  have hB2_final : ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
        ((L / (t : ℝ)) * ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d) ≤
      (Real.exp 20 * (12 * Real.exp 22 + 1)) * Real.log (t : ℝ) ^ (-(23 / 200 : ℝ)) := by
    have hstep1 : (L / (t : ℝ)) * ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d ≤
        (12 * Real.exp 22 + 1) * (L * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ))) := by
      calc (L / (t : ℝ)) * ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d
          ≤ (L / (t : ℝ)) * ((12 * Real.exp 22 + 1) * (t : ℝ) * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hwirs (by positivity)
        _ = (12 * Real.exp 22 + 1) * (L * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ))) := by
            field_simp
    have hstep2 : (2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) ≤
        Real.exp 20 * (Real.log (t : ℝ) ^ ((7 / 8 : ℝ)) * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ))) := by
      calc (2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)
          ≤ Real.log (t : ℝ) ^ ((7 / 8 : ℝ)) * (Real.exp 20 * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul h2K hexp_half (by positivity) (by positivity)
        _ = Real.exp 20 * (Real.log (t : ℝ) ^ ((7 / 8 : ℝ)) * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    have hpow_comb : Real.log (t : ℝ) ^ ((7 / 8 : ℝ)) * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ)) *
        (L * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ))) = Real.log (t : ℝ) ^ (-(23 / 200 : ℝ)) := by
      dsimp only [L]
      rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]
      congr 1; norm_num
    calc ((2 : ℝ) ^ K * Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p)) *
            ((L / (t : ℝ)) * ∑ d ∈ Finset.Icc 1 t, ((1 : ℝ) / 2) ^ bigOmega d)
        ≤ (Real.exp 20 * (Real.log (t : ℝ) ^ ((7 / 8 : ℝ)) * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ)))) *
            ((12 * Real.exp 22 + 1) * (L * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul hstep2 hstep1 (by positivity) (by positivity)
      _ = (Real.exp 20 * (12 * Real.exp 22 + 1)) * (Real.log (t : ℝ) ^ ((7 / 8 : ℝ)) * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ)) *
            (L * Real.log (t : ℝ) ^ (-(1 / 2 : ℝ)))) := by ring
      _ = (Real.exp 20 * (12 * Real.exp 22 + 1)) * Real.log (t : ℝ) ^ (-(23 / 200 : ℝ)) := by rw [hpow_comb]
  have hrpow_mono : Real.log (t : ℝ) ^ (-(23 / 200 : ℝ)) ≤ Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  exact le_trans hsum_B2 (le_trans hB2_final (mul_le_mul_of_nonneg_left hrpow_mono (by positivity)))

/-- Upper bound: for all sufficiently large `t`, the density `dₜ` of `DivisorSumSet t` satisfies
`dₜ < 1 / (log t) ^ (1 / 200)`. -/
private lemma divisorSumSet_density_upper :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ dₜ : ℝ, (DivisorSumSet t).HasDensity dₜ →
      dₜ < 1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200) := by
  classical
  let CB1 : ℝ := (15 / 4 : ℝ) * Real.exp 13
  let CB2 : ℝ := Real.exp 20 * (12 * Real.exp 22 + 1)
  have hlog_tendsto : Filter.Tendsto (fun t : ℕ => Real.log (t : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_tendsto : Filter.Tendsto (fun t : ℕ => Real.log (Real.log (t : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog_tendsto
  have hrpow_tendsto : Filter.Tendsto (fun t : ℕ => Real.log (t : ℝ) ^ ((1 : ℝ) / 200))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp hlog_tendsto
  filter_upwards [hrpow_tendsto.eventually_gt_atTop (1 + CB1 + CB2),
    hloglog_tendsto.eventually_ge_atTop 2,
    hlog_tendsto.eventually_ge_atTop 10,
    Filter.eventually_ge_atTop 100] with t hrpow_big hloglog_ge2 hlog_ge10 ht100 dₜ hdₜ
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlog_pos : (0 : ℝ) < Real.log (t : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (t : ℝ) := by linarith
  let L : ℝ := Real.log (t : ℝ) ^ ((1 : ℝ) / 100)
  have hL_ge1 : (1 : ℝ) ≤ L := Real.one_le_rpow hlog_ge1 (by norm_num)
  have hL_pos : (0 : ℝ) < L := by linarith
  let B : ℕ := ⌊(t : ℝ) / L⌋₊
  let K : ℕ := ⌊(5 / 4 : ℝ) * Real.log (Real.log (t : ℝ))⌋₊
  have hK_ge2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ (5 / 4 : ℝ) * Real.log (Real.log (t : ℝ)) := by linarith
    exact Nat.le_floor this
  have hK_pos : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ (5 / 4 : ℝ) * Real.log (Real.log (t : ℝ)) :=
    Nat.floor_le (by linarith)
  have hK_ge : (5 / 4 : ℝ) * Real.log (Real.log (t : ℝ)) - 1 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one ((5 / 4 : ℝ) * Real.log (Real.log (t : ℝ)))
    linarith
  have hB_le_t : B ≤ t := by
    have h1 : (t : ℝ) / L ≤ (t : ℝ) := div_le_self ht_pos.le hL_ge1
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hB_le : (B : ℝ) ≤ (t : ℝ) / L := Nat.floor_le (div_nonneg ht_pos.le hL_pos.le)
  have hB_gt : (t : ℝ) / L < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  set P := (Finset.Icc 1 t).filter Nat.Prime
  let eFn : ℕ → ℕ := fun p => Nat.log p t + 1
  let Q : ℕ := ∏ p ∈ P, p ^ K
  let M : ℕ := ∏ p ∈ P, p ^ (eFn p + K)
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hdQ_dvd_M : ∀ d ∈ Finset.Icc 1 t, d * Q ∣ M := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have hM_split : M = (∏ p ∈ P, p ^ eFn p) * Q := by
      simp only [M, Q, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => pow_add p (eFn p) K
    rw [hM_split]
    refine mul_dvd_mul_right ?_ Q
    have hd_ne : d ≠ 0 := by omega
    have hprod_d : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      have h := Nat.prod_factorization_pow_eq_self hd_ne
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h.symm
    have hsub_d : d.primeFactors ⊆ P := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hle : p ≤ d := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.one_le, le_trans hle hd.2⟩, hp'⟩
    have hd_eq : d = ∏ p ∈ P, p ^ d.factorization p := by
      conv_lhs => rw [hprod_d]
      refine Finset.prod_subset hsub_d fun p _ hnot => ?_
      have h0 : d.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hnot
      simp [h0]
    rw [hd_eq]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    refine pow_dvd_pow p ?_
    by_cases hpd : p ∣ d
    · have hpow_le : p ^ d.factorization p ≤ t :=
        le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)) hd.2
      have hlog_le : d.factorization p ≤ Nat.log p t :=
        (Nat.le_log_iff_pow_le hp'.one_lt (by omega)).mpr hpow_le
      dsimp only [eFn]; omega
    · have h0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpd
      rw [h0]; omega
  have hd_dvd_M : ∀ d, 1 ≤ d → d ≤ t → d ∣ M := fun d h1 h2 =>
    dvd_trans (dvd_mul_right d Q) (hdQ_dvd_M d (Finset.mem_Icc.mpr ⟨h1, h2⟩))
  have hQ_dvd_M : Q ∣ M := by
    have := hdQ_dvd_M 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simpa using this
  have hdₜ_eq : dₜ = (({n ∈ Finset.Icc 1 M | n ∈ DivisorSumSet t}).card : ℝ) / (M : ℝ) :=
    tendsto_nhds_unique hdₜ (hasDensity_of_periodic hM_pos (divisorSumSet_periodic hM_pos hd_dvd_M))
  let SA := (Finset.Icc 1 M).filter (fun n => n ∈ DivisorSumSet t ∧ ∀ d ∈ Finset.Icc (B + 1) t, ¬ d ∣ n)
  let SB1 := (Finset.Icc 1 M).filter (fun n => K ≤ omegaTrunc t K n)
  let SB2 := (Finset.Icc 1 M).filter (fun n => omegaTrunc t K n < K ∧ ∃ d ∈ Finset.Icc (B + 1) t, d ∣ n)
  have hcover : (Finset.Icc 1 M).filter (fun n => n ∈ DivisorSumSet t) ⊆ SA ∪ SB1 ∪ SB2 := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, SA, SB1, SB2] at hn ⊢
    by_cases hΩ : K ≤ omegaTrunc t K n
    · exact Or.inl (Or.inr ⟨hn.1, hΩ⟩)
    · push Not at hΩ
      by_cases hex : ∃ d ∈ Finset.Icc (B + 1) t, d ∣ n
      · exact Or.inr ⟨hn.1, hΩ, hex⟩
      · push Not at hex
        exact Or.inl (Or.inl ⟨hn.1, hn.2, hex⟩)
  have hcard_split : (({n ∈ Finset.Icc 1 M | n ∈ DivisorSumSet t}).card : ℝ) ≤
      (SA.card : ℝ) + (SB1.card : ℝ) + (SB2.card : ℝ) := by
    have hnat : ({n ∈ Finset.Icc 1 M | n ∈ DivisorSumSet t}).card ≤ SA.card + SB1.card + SB2.card := by
      calc ({n ∈ Finset.Icc 1 M | n ∈ DivisorSumSet t}).card
          ≤ (SA ∪ SB1 ∪ SB2).card := Finset.card_le_card hcover
        _ ≤ (SA ∪ SB1).card + SB2.card := Finset.card_union_le _ _
        _ ≤ SA.card + SB1.card + SB2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    exact_mod_cast hnat
  have hA_bound : (SA.card : ℝ) / (M : ℝ) ≤ Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) :=
    upper_caseA_bound ht_pos hlog_pos hM_pos hd_dvd_M hB_le_t hB_le fun n hn => by
      simp only [SA, Finset.mem_filter] at hn
      exact ⟨hn.1, hn.2.1, hn.2.2⟩
  have hB1_bound : (SB1.card : ℝ) / (M : ℝ) ≤ CB1 * Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) :=
    upper_caseB1_bound ht100 hlog_ge10 hloglog_ge2 hK_pos hK_ge hM_pos hQ_dvd_M
  have hB2_bound : (SB2.card : ℝ) / (M : ℝ) ≤ CB2 * Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) :=
    upper_caseB2_bound ht100 hlog_ge10 hK_pos hK_le hB_gt hM_pos hdQ_dvd_M fun n hn => by
      simp only [SB2, Finset.mem_filter] at hn
      exact ⟨hn.1, hn.2.1, hn.2.2⟩
  have hdt_le : dₜ ≤ (1 + CB1 + CB2) * Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) := by
    rw [hdₜ_eq]
    calc (({n ∈ Finset.Icc 1 M | n ∈ DivisorSumSet t}).card : ℝ) / (M : ℝ)
        ≤ ((SA.card : ℝ) + (SB1.card : ℝ) + (SB2.card : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_right hcard_split hM_posR.le
      _ = (SA.card : ℝ) / (M : ℝ) + (SB1.card : ℝ) / (M : ℝ) + (SB2.card : ℝ) / (M : ℝ) := by ring
      _ ≤ (1 + CB1 + CB2) * Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) := by linarith
  have hstrict : (1 + CB1 + CB2) * Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) <
      1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200) := by
    have hsplit_pow : Real.log (t : ℝ) ^ (-(1 / 100 : ℝ)) =
        (1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200)) * (1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200)) := by
      rw [one_div_mul_one_div, ← Real.rpow_add hlog_pos, Real.rpow_neg hlog_pos.le, one_div]
      norm_num
    rw [hsplit_pow]
    have hr_pos : (0 : ℝ) < Real.log (t : ℝ) ^ ((1 : ℝ) / 200) := Real.rpow_pos_of_pos hlog_pos _
    have hlt1 : (1 + CB1 + CB2) * (1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200)) < 1 := by
      rw [mul_one_div, div_lt_one hr_pos]; exact hrpow_big
    calc (1 + CB1 + CB2) * ((1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200)) * (1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200)))
        = ((1 + CB1 + CB2) * (1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200))) * (1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200)) := by ring
      _ < 1 * (1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200)) :=
          mul_lt_mul_of_pos_right hlt1 (div_pos one_pos hr_pos)
      _ = 1 / Real.log (t : ℝ) ^ ((1 : ℝ) / 200) := one_mul _
  exact lt_of_le_of_lt hdt_le hstrict

end DensityBoundsProof

set_option linter.unusedVariables false in
theorem erdos_859.variants.erdos_upper_lower_bounds : ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ), ∃ t₀ : ℕ,
    ∀ᶠ t in atTop, ∃ dₜ : ℝ, (DivisorSumSet t).HasDensity dₜ ∧
    1 / Real.log t ^ c₃ < dₜ ∧ dₜ < 1 / Real.log t ^ c₄ := by
  classical
  refine ⟨13, by norm_num, 1 / 200, by norm_num, 0, ?_⟩
  filter_upwards [divisorSumSet_density_lower, divisorSumSet_density_upper,
    Filter.eventually_ge_atTop 1] with t hlow hup ht1
  have hM_pos : 0 < t.factorial := Nat.factorial_pos t
  have hdvd : ∀ d, 1 ≤ d → d ≤ t → d ∣ t.factorial := fun d h1 h2 => Nat.dvd_factorial h1 h2
  have hdens := hasDensity_of_periodic hM_pos (divisorSumSet_periodic hM_pos hdvd)
  exact ⟨_, hdens, hlow _ hdens, hup _ hdens⟩

end Erdos859
