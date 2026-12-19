import WalkCalendar

namespace YuWeightedBurning.SlotPacking

open scoped BigOperators

def capacity (width : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, width j

theorem capacity_succ (width : ℕ → ℕ) (k : ℕ) :
    capacity width (k + 1) = capacity width k + width k :=
  Finset.sum_range_succ _ _

private theorem centers_of_exact_capacity {m W : ℕ} (widthOf : ℕ → ℕ)
    (widthLe : ∀ j, widthOf j ≤ 2 * (j / W) + 1)
    (priorEnough : ∀ j, m * (widthOf j - 1) ≤ capacity widthOf j)
    (widthPos : ∀ j, 0 < widthOf j) (k : ℕ) (sizes : Fin (m + 1) → ℕ)
    (total : ∑ part, sizes part = capacity widthOf k) :
    ∃ center : ℕ → Fin (m + 1) × ℕ, ∀ part i, i < sizes part →
      ∃ j < k, (center j).1 = part ∧
        i ≤ (center j).2 + j / W ∧ (center j).2 ≤ i + j / W := by
  classical
  induction k generalizing sizes with
  | zero =>
    refine ⟨fun _ => (0, 0), fun part i hi => ?_⟩
    have h := Finset.single_le_sum (f := sizes) (fun _ _ => Nat.zero_le _) (Finset.mem_univ part)
    simp only [total, capacity, Finset.range_zero, Finset.sum_empty] at h
    omega
  | succ k prior =>
    let radius := k / W
    let width := widthOf k
    have fitsWidth : width ≤ 2 * radius + 1 := widthLe k
    have positive : 0 < width := widthPos k
    have totalEq : ∑ part, sizes part = capacity widthOf k + width := by
      simpa only [capacity_succ, width] using total
    have large : ∃ part, width ≤ sizes part := by
      by_contra! small
      have sumBound := Finset.sum_le_sum (s := Finset.univ) (f := sizes)
        (g := fun _ => width - 1) (fun part _ => by have := small part; omega)
      have upper : ∑ part, sizes part ≤ m * (width - 1) + (width - 1) := by
        simpa [Nat.add_mul] using sumBound
      have previous : m * (width - 1) ≤ capacity widthOf k := priorEnough k
      omega
    obtain ⟨side, hside⟩ := large
    let shorter := Function.update sizes side (sizes side - width)
    have relation : (∑ part, shorter part) + width = ∑ part, sizes part := by
      calc
        _ = ∑ part : Fin (m + 1), (shorter part + if part = side then width else 0) := by
          simp [Finset.sum_add_distrib]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro part _
          by_cases equal : part = side
          · subst part
            simp [shorter, Nat.sub_add_cancel hside]
          · simp [shorter, equal]
    have rest : ∑ part, shorter part = capacity widthOf k := by omega
    obtain ⟨before, covered⟩ := prior shorter rest
    let center (j : ℕ) := if j = k then (side, shorter side + radius) else before j
    refine ⟨center, fun part i hi => ?_⟩
    by_cases old : i < shorter part
    · obtain ⟨j, hj, position⟩ := covered part i old
      exact ⟨j, by omega, by simpa [center, Nat.ne_of_lt hj] using position⟩
    · have equal : part = side := by
        by_contra ne
        exact old (by simpa [shorter, ne] using hi)
      subst part
      have start : shorter side = sizes side - width := by simp [shorter]
      refine ⟨k, by omega, ?_⟩
      simp only [center, ite_true, true_and]
      change i ≤ shorter side + radius + radius ∧ shorter side + radius ≤ i + radius
      omega

theorem centers_of_capacity {m W k : ℕ} (widthOf : ℕ → ℕ)
    (widthLe : ∀ j, widthOf j ≤ 2 * (j / W) + 1)
    (priorEnough : ∀ j, m * (widthOf j - 1) ≤ capacity widthOf j)
    (widthPos : ∀ j, 0 < widthOf j) (sizes : Fin (m + 1) → ℕ)
    (enough : ∑ part, sizes part ≤ capacity widthOf k) :
    ∃ center : ℕ → Fin (m + 1) × ℕ, ∀ part i, i < sizes part →
      ∃ j < k, (center j).1 = part ∧
        i ≤ (center j).2 + j / W ∧ (center j).2 ≤ i + j / W := by
  classical
  let spare := capacity widthOf k - ∑ part, sizes part
  let padded (part : Fin (m + 1)) := sizes part + if part = 0 then spare else 0
  have hpadded : ∑ part, padded part = capacity widthOf k := by
    simpa [padded, Finset.sum_add_distrib, spare] using Nat.add_sub_of_le enough
  obtain ⟨center, covered⟩ := centers_of_exact_capacity widthOf widthLe priorEnough widthPos k padded hpadded
  exact ⟨center, fun part i hi =>
    covered part i (hi.trans_le (Nat.le_add_right _ _))⟩

end YuWeightedBurning.SlotPacking
