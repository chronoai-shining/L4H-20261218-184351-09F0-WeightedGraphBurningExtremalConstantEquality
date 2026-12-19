import FlexiblePathPacking

namespace YuWeightedBurning.SlotPacking

open scoped BigOperators

private def shortenedWidth (W j : ℕ) : ℕ :=
  if j = W then 2 else 2 * (j / W) + 1

private theorem shortened_capacity {W : ℕ} (positive : 0 < W) (k : ℕ) :
    capacity (shortenedWidth W) k + (if W < k then 1 else 0) = walkCapacity W k := by
  induction k with
  | zero => simp [capacity, walkCapacity]
  | succ k ih =>
    rw [capacity_succ, walkCapacity_succ]
    by_cases atSlot : k = W
    · subst k
      simp [shortenedWidth, Nat.div_self positive] at ih ⊢
      omega
    · have same : W < k + 1 ↔ W < k := by omega
      rw [if_congr same rfl rfl]
      simp only [shortenedWidth, atSlot, ite_false]
      omega

private theorem whole_block_lower {W : ℕ} (positive : 0 < W) (k : ℕ) :
    W * (k / W) ^ 2 ≤ walkCapacity W k := by
  have fits : W * (k / W) ≤ k := by
    simpa [Nat.mul_comm W] using Nat.div_mul_le_self k W
  have bound : (W * (k / W)) ^ 2 ≤ W * walkCapacity W k :=
    (Nat.pow_le_pow_left fits 2).trans (sq_le_weighted_walkCapacity positive k)
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    W * (W * (k / W) ^ 2) = (W * (k / W)) ^ 2 := by ring
    _ ≤ W * walkCapacity W k := bound

private theorem walkCapacity_mono (W : ℕ) : Monotone (walkCapacity W) := by
  intro a b le
  exact Finset.sum_le_sum_of_subset (Finset.range_mono le)

private theorem previous_slots {m W : ℕ} (large : 2 ≤ W) (wide : 2 * m ≤ W + 1)
    (k : ℕ) : m * (shortenedWidth W k - 1) ≤ capacity (shortenedWidth W) k := by
  have positive : 0 < W := by omega
  have hcap := shortened_capacity positive k
  rcases lt_trichotomy k W with before | atSlot | after
  · simp [shortenedWidth, before.ne, Nat.div_eq_of_lt before]
  · subst k
    have bound := whole_block_lower positive W
    simp only [Nat.div_self positive, one_pow, mul_one] at bound
    simp [shortenedWidth] at hcap ⊢
    omega
  · let r := k / W
    have rPos : 0 < r := Nat.div_pos after.le positive
    have smaller := whole_block_lower positive k
    change W * r ^ 2 ≤ walkCapacity W k at smaller
    simp only [after, ite_true] at hcap
    simp only [shortenedWidth, after.ne', ite_false]
    have desired : m * (2 * r) ≤ capacity (shortenedWidth W) k := by
      have left : m * (2 * r) ≤ (W + 1) * r := by
        calc
          m * (2 * r) = (2 * m) * r := by ring
          _ ≤ (W + 1) * r := Nat.mul_le_mul_right r wide
      by_cases one : r = 1
      · have atW := whole_block_lower positive W
        simp only [Nat.div_self positive, one_pow, mul_one] at atW
        have initial : W + 3 ≤ walkCapacity W (W + 1) := by
          rw [walkCapacity_succ, Nat.div_self positive]
          omega
        have hd := initial.trans (walkCapacity_mono W (by omega : W + 1 ≤ k))
        rw [one, Nat.mul_one] at left
        rw [one]
        simpa using (show m * (2 * 1) ≤ capacity (shortenedWidth W) k by
          have enough : W + 2 ≤ capacity (shortenedWidth W) k := by omega
          exact (by simpa using left : m * (2 * 1) ≤ W + 1).trans (by omega))
      · have rTwo : 2 ≤ r := by omega
        have times : W + 2 ≤ W * r := by
          have h := Nat.mul_le_mul_left W rTwo
          omega
        have stronger : (W + 1) * r + 1 ≤ W * r ^ 2 := by
          have h := Nat.mul_le_mul_right r times
          rw [Nat.add_mul] at h
          rw [Nat.add_mul, Nat.one_mul, pow_two, ← Nat.mul_assoc]
          omega
        omega
    simpa [r] using desired

private theorem shortened_width_le {W : ℕ} (positive : 0 < W) (k : ℕ) :
    shortenedWidth W k ≤ 2 * (k / W) + 1 := by
  by_cases atSlot : k = W
  · subst k
    simp [shortenedWidth, Nat.div_self positive]
  · simp [shortenedWidth, atSlot]

private theorem shortened_width_pos (W k : ℕ) : 0 < shortenedWidth W k := by
  unfold shortenedWidth
  split <;> omega

private theorem enough_shortened_capacity {W n k : ℕ} (positive : 0 < W)
    (square : n * W ≤ k ^ 2) (outside : ∀ r ≥ 2, n ≠ W * r ^ 2) :
    n ≤ capacity (shortenedWidth W) k := by
  have nLe : n ≤ walkCapacity W k := by
    have bound := square.trans (sq_le_weighted_walkCapacity positive k)
    rw [Nat.mul_comm n W] at bound
    exact Nat.le_of_mul_le_mul_left bound positive
  have eq := shortened_capacity positive k
  by_cases large : W < k
  · simp only [large, ite_true] at eq
    by_contra! no
    have equal : n = walkCapacity W k := by omega
    have identity := walkCapacity_identity positive k
    rw [← equal, Nat.mul_comm W n] at identity
    have residueZero : k % W = 0 := by
      by_contra notZero
      have strict := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt k positive) (Nat.pos_of_ne_zero notZero)
      nlinarith
    have kEq : k = W * (k / W) := by
      simpa [residueZero, Nat.mul_comm W] using (Nat.div_add_mod k W).symm
    have rTwo : 2 ≤ k / W := by
      by_contra! small
      have fits := Nat.mul_le_mul_left W (show k / W ≤ 1 by omega)
      omega
    have scaled : n * W = k ^ 2 := by simp [residueZero] at identity; exact identity
    rw [kEq] at scaled
    have reduced : W * n = W * (W * (k / W) ^ 2) := by
      calc
        W * n = n * W := Nat.mul_comm _ _
        _ = (W * (k / W)) ^ 2 := scaled
        _ = _ := by ring
    exact outside (k / W) rTwo (Nat.eq_of_mul_eq_mul_left positive reduced)
  · simpa [large] using nLe.trans_eq eq.symm

/-- A single shortened slot covers the loss of one repeat per radius when
the number of walk positions is outside the possible exact-capacity orders. -/
theorem burningNumber_le_with_capacity_slack_of_indexed_covering_walks {V : Type*} [Fintype V]
    {G : SimpleGraph V} (connected : G.Connected) {w : V → ℕ}
    {W m : ℕ} (large : 2 ≤ W) (wide : 2 * m ≤ W + 1) (delays : ∀ v, w v ≤ W)
    (walk : Fin (m + 1) → ℕ → V)
    (steps : ∀ part i, walk part i = walk part (i + 1) ∨ G.Adj (walk part i) (walk part (i + 1)))
    (sizes : Fin (m + 1) → ℕ) (covers : ∀ v, ∃ part i, i < sizes part ∧ walk part i = v)
    (outside : ∀ r ≥ 2, (∑ part, sizes part) ≠ W * r ^ 2) :
    burningNumber G w connected ≤ ⌈Real.sqrt (((∑ part, sizes part : ℕ) : ℝ) * W)⌉₊ := by
  classical
  let n := ∑ part, sizes part
  let k := ⌈Real.sqrt ((n : ℝ) * W)⌉₊
  have square : n * W ≤ k ^ 2 := by
    have le : Real.sqrt ((n : ℝ) * W) ≤ k := Nat.le_ceil _
    have sq := Real.sq_sqrt (show 0 ≤ (n : ℝ) * W by positivity)
    exact_mod_cast (show (n : ℝ) * W ≤ (k : ℝ) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * W)])
  have positive : 0 < W := by omega
  have enough := enough_shortened_capacity positive square outside
  obtain ⟨centers, covered⟩ := centers_of_capacity (shortenedWidth W)
    (shortened_width_le positive) (previous_slots large wide) (shortened_width_pos W) sizes enough
  let S : Calendar V := fun t =>
    let center := centers (k - 1 - t)
    if t < k then some (walk center.1 center.2) else none
  apply (burningNumber_isLeast G w connected).2
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨part, i, hi, rfl⟩ := covers v
  obtain ⟨j, hj, samePart, lower, upper⟩ := covered part i hi
  refine reach_of_center (steps part) delays hj ?_ lower upper
  have flip : k - 1 - (k - 1 - j) = j := by omega
  have inTime : k - 1 - j < k := by omega
  simp [S, flip, inTime, samePart]

/-- Vertex-disjoint paths have exactly as many walk positions as the graph order. -/
theorem burningNumber_le_with_capacity_slack_of_disjoint_covering_paths {V : Type*} [Fintype V]
    {G : SimpleGraph V} (connected : G.Connected) {w : V → Nat}
    {W m : Nat} (large : 2 ≤ W) (wide : 2 * m ≤ W + 1) (delays : ∀ v, w v ≤ W)
    {a b : Fin (m + 1) → V} (paths : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (paths i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (paths i).support, v ∉ (paths j).support)
    (covers : ∀ v, ∃ i, v ∈ (paths i).support)
    (outside : ∀ r ≥ 2, Fintype.card V ≠ W * r ^ 2) :
    burningNumber G w connected ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * W)⌉₊ := by
  classical
  let sizes (i : Fin (m + 1)) := (paths i).length + 1
  let sets (i : Fin (m + 1)) := (paths i).support.toFinset
  have pairwise : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint sets := by
    intro i _ j _ ne
    simpa [sets, Finset.disjoint_left] using disjoint i j ne
  have union : (Finset.univ.biUnion sets : Finset V) = Finset.univ := by
    ext v
    obtain ⟨i, h⟩ := covers v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, by simpa [sets] using h⟩
  have total : (∑ i, sizes i) = Fintype.card V := by
    have count := congrArg Finset.card union
    rw [Finset.card_biUnion pairwise] at count
    simpa [sizes, sets, List.toFinset_card_of_nodup (simple _).support_nodup] using count
  rw [← total]
  refine burningNumber_le_with_capacity_slack_of_indexed_covering_walks connected large wide delays
    (fun i => (paths i).getVert) ?_ sizes ?_ (by simpa only [total] using outside)
  · intro i j
    by_cases before : j < (paths i).length
    · exact Or.inr ((paths i).adj_getVert_succ before)
    · exact Or.inl (((paths i).getVert_of_length_le (i := j) (by omega)).trans
        ((paths i).getVert_of_length_le (i := j + 1) (by omega)).symm)
  · intro v
    obtain ⟨i, hv⟩ := covers v
    refine ⟨i, (paths i).support.idxOf v, ?_, (paths i).getVert_support_idxOf hv⟩
    simpa only [sizes, SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr hv

end YuWeightedBurning.SlotPacking

#print axioms YuWeightedBurning.SlotPacking.burningNumber_le_with_capacity_slack_of_disjoint_covering_paths
