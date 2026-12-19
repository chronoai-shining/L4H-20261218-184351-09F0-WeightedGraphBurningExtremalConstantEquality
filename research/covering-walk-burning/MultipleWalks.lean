import WalkCalendar

namespace YuWeightedBurning

open scoped BigOperators

private def occupiedCost (extra length : Nat) : Nat :=
  if length = 0 then 0 else length + extra

private theorem centers_for_walks {m W k extra : Nat}
    (widthBound : ∀ j < k, 2 * (j / W) ≤ extra) (sizes : Fin (m + 1) → Nat)
    (capacity : ∑ side, occupiedCost extra (sizes side) ≤ walkCapacity W k + extra) :
    ∃ centers : Nat → Fin (m + 1) × Nat, ∀ side i, i < sizes side →
      ∃ j < k, (centers j).1 = side ∧
        i ≤ (centers j).2 + j / W ∧ (centers j).2 ≤ i + j / W := by
  classical
  induction k generalizing sizes with
  | zero =>
    refine ⟨fun _ => (0, 0), fun side i hi => ?_⟩
    have cost := Finset.single_le_sum
      (f := fun x => occupiedCost extra (sizes x)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ side)
    rw [show walkCapacity W 0 = 0 by simp [walkCapacity], zero_add] at capacity
    have oneSide : sizes side + extra = occupiedCost extra (sizes side) := by
      simp [occupiedCost, Nat.ne_of_gt (show 0 < sizes side by omega)]
    have bounds := (oneSide.le.trans cost).trans capacity
    omega
  | succ k prior =>
    by_cases empty : ∀ side, sizes side = 0
    · exact ⟨fun _ => (0,0), fun side i hi => by simp [empty side] at hi⟩
    push Not at empty
    obtain ⟨side, nonempty⟩ := empty
    let radius := k / W
    let width := 2 * radius + 1
    let shortened := Function.update sizes side (sizes side - width)
    have maxWaste : 2 * radius ≤ extra := widthBound k (by omega)
    have decreases : occupiedCost extra (sizes side - width) + width ≤
        occupiedCost extra (sizes side) := by
      by_cases reachesEnd : sizes side ≤ width
      · simp [occupiedCost, Nat.sub_eq_zero_of_le reachesEnd, nonempty]
        dsimp [width]
        omega
      · simp [occupiedCost, nonempty, Nat.sub_ne_zero_of_lt (by omega : width < sizes side)]
        omega
    have budgetConsumed :
        (∑ part, occupiedCost extra (shortened part)) + width ≤
          ∑ part, occupiedCost extra (sizes part) := by
      calc
        _ = ∑ part : Fin (m + 1),
            (occupiedCost extra (shortened part) + if part = side then width else 0) := by
          simp [Finset.sum_add_distrib]
        _ ≤ _ := Finset.sum_le_sum fun part _ => by
          by_cases same : part = side
          · subst part
            simpa [shortened] using decreases
          · simp [shortened, same]
    have remaining : ∑ part, occupiedCost extra (shortened part) ≤ walkCapacity W k + extra := by
      rw [walkCapacity_succ] at capacity
      change (∑ part, occupiedCost extra (sizes part)) ≤ walkCapacity W k + width + extra at capacity
      omega
    obtain ⟨before, covered⟩ := prior (fun j hj => widthBound j (by omega)) shortened remaining
    let center (j : Nat) := if j = k then (side, shortened side + radius) else before j
    refine ⟨center, fun part i hi => ?_⟩
    by_cases old : i < shortened part
    · obtain ⟨j, hj, position⟩ := covered part i old
      exact ⟨j, by omega, by simpa [center, Nat.ne_of_lt hj] using position⟩
    · have same : part = side := by
        by_contra ne
        exact old (by simpa [shortened, ne] using hi)
      subst part
      have start : shortened side = sizes side - width := by simp [shortened]
      refine ⟨k, by omega, ?_⟩
      simp only [center, ite_true, true_and]
      dsimp [width] at start
      change i ≤ shortened side + radius + radius ∧ shortened side + radius ≤ i + radius
      omega

/-- A cover by m+1 walks costs at most 2m extra rounds beyond the square-root
bound for the total number of positions in the walks. -/
theorem burningNumber_le_of_indexed_covering_walks {V : Type*} [Fintype V]
    {G : SimpleGraph V} (connected : G.Connected) {w : V → Nat}
    {W : Nat} (positive : 0 < W) (delays : ∀ v, w v ≤ W) {m : Nat}
    (walk : Fin (m+1) → Nat → V)
    (steps : ∀ side i, walk side i = walk side (i+1) ∨ G.Adj (walk side i) (walk side (i+1)))
    (sizes : Fin (m+1) → Nat) (covers : ∀ v, ∃ side i, i < sizes side ∧ walk side i = v) :
    burningNumber G w connected ≤ ⌈Real.sqrt (((∑ side, sizes side : Nat) : ℝ) * W)⌉₊ + 2*m := by
  classical
  let n := ∑ side, sizes side
  let s := ⌈Real.sqrt ((n : ℝ) * W)⌉₊
  let k := s + 2*m
  let extra := 2 * (k / W)
  have square : n * W ≤ s^2 := by
    have le : Real.sqrt ((n : ℝ) * W) ≤ s := Nat.le_ceil _
    have sq := Real.sq_sqrt (show 0 ≤ (n : ℝ) * W by positivity)
    exact_mod_cast (show (n : ℝ) * W ≤ (s : ℝ)^2 by
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * W)])
  have waste : extra * W ≤ 2*k := by
    simpa [extra, Nat.mul_assoc] using Nat.mul_le_mul_left 2 (Nat.div_mul_le_self k W)
  have enough : n + m*extra ≤ walkCapacity W k := by
    apply Nat.le_of_mul_le_mul_right (c := W) _ positive
    rw [Nat.add_mul, Nat.mul_assoc]
    calc
      n * W + m * (extra * W) ≤ s^2 + m * (2*k) :=
        Nat.add_le_add square (Nat.mul_le_mul_left m waste)
      _ ≤ k^2 := by
        have eq : k^2 = s^2 + m*(2*k) + 2*m*s := by dsimp [k]; ring
        omega
      _ ≤ walkCapacity W k * W := by
        simpa only [Nat.mul_comm (walkCapacity W k) W] using sq_le_weighted_walkCapacity positive k
  have total : ∑ side, occupiedCost extra (sizes side) ≤ walkCapacity W k + extra := by
    calc
      _ ≤ ∑ side, (sizes side + extra) := Finset.sum_le_sum fun side _ => by
        simp only [occupiedCost]; split <;> omega
      _ = n + m*extra + extra := by simp [n, Finset.sum_add_distrib, Nat.add_mul, Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add_right enough _
  obtain ⟨centers, covered⟩ := centers_for_walks
    (fun j hj => Nat.mul_le_mul_left 2 (Nat.div_le_div_right hj.le)) sizes total
  let S : Calendar V := fun t =>
    let center := centers (k - 1 - t)
    if t < k then some (walk center.1 center.2) else none
  apply (burningNumber_isLeast G w connected).2
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨side, i, hi, rfl⟩ := covers v
  obtain ⟨j, hj, sameSide, lower, upper⟩ := covered side i hi
  refine reach_of_center (steps side) delays hj ?_ lower upper
  have flip : k - 1 - (k - 1 - j) = j := by omega
  have inTime : k - 1 - j < k := by omega
  simp [S, flip, inTime, sameSide]


/-- Vertex-disjoint paths have exactly as many walk positions as the graph order. -/
theorem burningNumber_le_of_disjoint_covering_paths {V : Type*} [Fintype V]
    {G : SimpleGraph V} (connected : G.Connected) {w : V → Nat}
    {W m : Nat} (positive : 0 < W) (delays : ∀ v, w v ≤ W)
    {a b : Fin (m + 1) → V} (paths : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (paths i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (paths i).support, v ∉ (paths j).support)
    (covers : ∀ v, ∃ i, v ∈ (paths i).support) :
    burningNumber G w connected ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * W)⌉₊ + 2*m := by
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
  refine burningNumber_le_of_indexed_covering_walks connected positive delays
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

/-- The normalized bound for graphs with a bounded number of covering paths. -/
theorem burningRatio_le_one_add_of_disjoint_covering_paths {V : Type*} [Fintype V]
    {G : SimpleGraph V} (connected : G.Connected) {w : V → Nat}
    {m : Nat} (positive : 0 < maximumDelay w)
    {a b : Fin (m + 1) → V} (paths : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (paths i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (paths i).support, v ∉ (paths j).support)
    (covers : ∀ v, ∃ i, v ∈ (paths i).support) :
    burningRatio G w connected ≤ 1 +
      (2*(m : ℝ) + 1) / Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w) := by
  let root := Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)
  have : Nonempty V := connected.nonempty
  have rootPos : 0 < root := by
    apply Real.sqrt_pos.2
    exact mul_pos (by exact_mod_cast Fintype.card_pos (α := V)) (by exact_mod_cast positive)
  have delays (v : V) : w v ≤ maximumDelay w := Finset.le_sup (f := w) (Finset.mem_univ v)
  have number := burningNumber_le_of_disjoint_covering_paths connected positive delays
    paths simple disjoint covers
  have numberReal : (burningNumber G w connected : ℝ) ≤ (⌈root⌉₊ : ℝ) + 2*(m : ℝ) := by
    dsimp [root]
    exact_mod_cast number
  have ceiling : (⌈root⌉₊ : ℝ) < root + 1 := Nat.ceil_lt_add_one (le_of_lt rootPos)
  change (burningNumber G w connected : ℝ) / root ≤ 1 + (2*(m : ℝ) + 1) / root
  have split : (root + (2*(m : ℝ) + 1)) / root = 1 + (2*(m : ℝ) + 1) / root := by
    rw [add_div, div_self (ne_of_gt rootPos)]
  rw [← split]
  exact (div_le_div_iff_of_pos_right rootPos).2 (by linarith)

end YuWeightedBurning

#print axioms YuWeightedBurning.burningNumber_le_of_indexed_covering_walks

#print axioms YuWeightedBurning.burningRatio_le_one_add_of_disjoint_covering_paths
