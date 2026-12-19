import WalkCalendar

namespace YuWeightedBurning

open scoped BigOperators

private theorem preceding_capacity {m W : ℕ} (positive : 0 < W)
    (wide : 2 * m ≤ W) (k : ℕ) :
    m * (2 * (k / W)) ≤ walkCapacity W k := by
  let r := k / W
  have kr : W * r ≤ k := by
    simpa [r, Nat.mul_comm W] using Nat.div_mul_le_self k W
  have bound : (W * r) ^ 2 ≤ W * walkCapacity W k :=
    (Nat.pow_le_pow_left kr 2).trans (sq_le_weighted_walkCapacity positive k)
  have cancel : W * r ^ 2 ≤ walkCapacity W k := by
    apply Nat.le_of_mul_le_mul_left _ positive
    calc
      W * (W * r ^ 2) = (W * r) ^ 2 := by ring
      _ ≤ W * walkCapacity W k := bound
  have rSquare : r ≤ r ^ 2 := by
    rcases Nat.eq_zero_or_pos r with zero | nonzero
    · simp [zero]
    · simpa [pow_two] using Nat.mul_le_mul_left r nonzero
  calc
    m * (2 * r) = (2 * m) * r := by ring
    _ ≤ W * r := Nat.mul_le_mul_right r wide
    _ ≤ W * r ^ 2 := Nat.mul_le_mul_left W rSquare
    _ ≤ _ := cancel

private theorem centers_of_exact_capacity {m W : ℕ} (positive : 0 < W)
    (wide : 2 * m ≤ W) (k : ℕ) (sizes : Fin (m + 1) → ℕ)
    (total : ∑ part, sizes part = walkCapacity W k) :
    ∃ center : ℕ → Fin (m + 1) × ℕ, ∀ part i, i < sizes part →
      ∃ j < k, (center j).1 = part ∧
        i ≤ (center j).2 + j / W ∧ (center j).2 ≤ i + j / W := by
  classical
  induction k generalizing sizes with
  | zero =>
    refine ⟨fun _ => (0, 0), fun part i hi => ?_⟩
    have h := Finset.single_le_sum (f := sizes) (fun _ _ => Nat.zero_le _) (Finset.mem_univ part)
    simp only [total, walkCapacity, Finset.range_zero, Finset.sum_empty] at h
    omega
  | succ k prior =>
    let radius := k / W
    let width := 2 * radius + 1
    have totalEq : ∑ part, sizes part = walkCapacity W k + width := by
      simpa only [walkCapacity_succ, width, radius] using total
    have large : ∃ part, width ≤ sizes part := by
      by_contra! small
      have sumBound := Finset.sum_le_sum (s := Finset.univ) (f := sizes)
        (g := fun _ => 2 * radius) (fun part _ => by have := small part; omega)
      have upper : ∑ part, sizes part ≤ m * (2 * radius) + 2 * radius := by
        simpa [Nat.add_mul] using sumBound
      dsimp only [width] at totalEq
      have previous : m * (2 * radius) ≤ walkCapacity W k := preceding_capacity positive wide k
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
    have rest : ∑ part, shorter part = walkCapacity W k := by omega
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

private theorem centers_of_capacity {m W k : ℕ} (positive : 0 < W)
    (wide : 2 * m ≤ W) (sizes : Fin (m + 1) → ℕ)
    (enough : ∑ part, sizes part ≤ walkCapacity W k) :
    ∃ center : ℕ → Fin (m + 1) × ℕ, ∀ part i, i < sizes part →
      ∃ j < k, (center j).1 = part ∧
        i ≤ (center j).2 + j / W ∧ (center j).2 ≤ i + j / W := by
  classical
  let spare := walkCapacity W k - ∑ part, sizes part
  let padded (part : Fin (m + 1)) := sizes part + if part = 0 then spare else 0
  have hpadded : ∑ part, padded part = walkCapacity W k := by
    simpa [padded, Finset.sum_add_distrib, spare] using Nat.add_sub_of_le enough
  obtain ⟨center, covered⟩ := centers_of_exact_capacity positive wide k padded hpadded
  exact ⟨center, fun part i hi =>
    covered part i (hi.trans_le (Nat.le_add_right _ _))⟩

/-- With enough repeated slots at each radius, a collection of walks needs no
additive rounds beyond the square-root bound on its total number of positions. -/
theorem burningNumber_le_exact_of_indexed_covering_walks {V : Type*} [Fintype V]
    {G : SimpleGraph V} (connected : G.Connected) {w : V → ℕ}
    {W m : ℕ} (positive : 0 < W) (wide : 2 * m ≤ W) (delays : ∀ v, w v ≤ W)
    (walk : Fin (m + 1) → ℕ → V)
    (steps : ∀ part i, walk part i = walk part (i + 1) ∨ G.Adj (walk part i) (walk part (i + 1)))
    (sizes : Fin (m + 1) → ℕ) (covers : ∀ v, ∃ part i, i < sizes part ∧ walk part i = v) :
    burningNumber G w connected ≤ ⌈Real.sqrt (((∑ part, sizes part : ℕ) : ℝ) * W)⌉₊ := by
  classical
  let n := ∑ part, sizes part
  let k := ⌈Real.sqrt ((n : ℝ) * W)⌉₊
  have square : n * W ≤ k ^ 2 := by
    have le : Real.sqrt ((n : ℝ) * W) ≤ k := Nat.le_ceil _
    have sq := Real.sq_sqrt (show 0 ≤ (n : ℝ) * W by positivity)
    exact_mod_cast (show (n : ℝ) * W ≤ (k : ℝ) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * W)])
  have enough : n ≤ walkCapacity W k := by
    have bound := square.trans (sq_le_weighted_walkCapacity positive k)
    rw [Nat.mul_comm n W] at bound
    exact Nat.le_of_mul_le_mul_left bound positive
  obtain ⟨centers, covered⟩ := centers_of_capacity positive wide sizes enough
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
theorem burningNumber_le_exact_of_disjoint_covering_paths {V : Type*} [Fintype V]
    {G : SimpleGraph V} (connected : G.Connected) {w : V → Nat}
    {W m : Nat} (positive : 0 < W) (wide : 2 * m ≤ W) (delays : ∀ v, w v ≤ W)
    {a b : Fin (m + 1) → V} (paths : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (paths i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (paths i).support, v ∉ (paths j).support)
    (covers : ∀ v, ∃ i, v ∈ (paths i).support) :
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
  refine burningNumber_le_exact_of_indexed_covering_walks connected positive wide delays
    (fun i => (paths i).getVert) ?_ sizes ?_
  · intro i j
    by_cases before : j < (paths i).length
    · exact Or.inr ((paths i).adj_getVert_succ before)
    · exact Or.inl (((paths i).getVert_of_length_le (i := j) (by omega)).trans
        ((paths i).getVert_of_length_le (i := j + 1) (by omega)).symm)
  · intro v
    obtain ⟨i, hv⟩ := covers v
    refine ⟨i, (paths i).support.idxOf v, ?_, (paths i).getVert_support_idxOf hv⟩
    simpa only [sizes, SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr hv

/-- Normalized upper bound when the number of covering paths may grow with the delay. -/
theorem burningRatio_lt_one_add_of_wide_delay {V : Type*} [Fintype V]
    {G : SimpleGraph V} (connected : G.Connected) {w : V → ℕ}
    {m : ℕ} (positive : 0 < maximumDelay w) (wide : 2 * m ≤ maximumDelay w)
    {a b : Fin (m + 1) → V} (paths : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (paths i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (paths i).support, v ∉ (paths j).support)
    (covers : ∀ v, ∃ i, v ∈ (paths i).support) :
    burningRatio G w connected <
      1 + 1 / Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w) := by
  let root := Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)
  have : Nonempty V := connected.nonempty
  have rootPos : 0 < root := by
    apply Real.sqrt_pos.2
    exact mul_pos (by exact_mod_cast Fintype.card_pos (α := V)) (by exact_mod_cast positive)
  have delays (v : V) : w v ≤ maximumDelay w := Finset.le_sup (f := w) (Finset.mem_univ v)
  have number := burningNumber_le_exact_of_disjoint_covering_paths connected positive wide delays
    paths simple disjoint covers
  have numberReal : (burningNumber G w connected : ℝ) ≤ (⌈root⌉₊ : ℝ) := by
    dsimp [root]
    exact_mod_cast number
  have ceiling : (⌈root⌉₊ : ℝ) < root + 1 := Nat.ceil_lt_add_one rootPos.le
  change (burningNumber G w connected : ℝ) / root < 1 + 1 / root
  calc
    _ < (root + 1) / root :=
      (div_lt_div_iff_of_pos_right rootPos).2 (numberReal.trans_lt ceiling)
    _ = _ := by rw [add_div, div_self rootPos.ne']

end YuWeightedBurning

#print axioms YuWeightedBurning.burningNumber_le_exact_of_indexed_covering_walks
#print axioms YuWeightedBurning.burningNumber_le_exact_of_disjoint_covering_paths
#print axioms YuWeightedBurning.burningRatio_lt_one_add_of_wide_delay
