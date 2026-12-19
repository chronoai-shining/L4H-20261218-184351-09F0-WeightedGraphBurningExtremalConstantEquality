import ExactPathPacking

namespace YuWeightedBurning

variable {V : Type*} {G : SimpleGraph V}

private def IsPathPartition (G : SimpleGraph V) (parts : List (List V)) : Prop :=
  (∀ p ∈ parts, p ≠ [] ∧ p.IsChain G.Adj) ∧
  parts.flatten.Nodup ∧ ∀ v : V, v ∈ parts.flatten

private theorem partition_of_perm {parts next : List (List V)}
    (partition : IsPathPartition G parts) (reorder : parts.Perm next) :
    IsPathPartition G next :=
  ⟨fun p hp => partition.1 p (reorder.mem_iff.mpr hp),
    reorder.flatten.nodup_iff.mp partition.2.1,
    fun v => reorder.flatten.mem_iff.mp (partition.2.2 v)⟩

private theorem singleton_partition [Fintype V] :
    ∃ parts : List (List V), IsPathPartition G parts := by
  classical
  let vertices : List V := Finset.univ.toList
  let parts := vertices.map fun v => [v]
  have flattenSingletons (l : List V) : (l.map fun v => [v]).flatten = l := by
    induction l <;> simp_all
  have flatten : parts.flatten = vertices := flattenSingletons vertices
  refine ⟨parts, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    simp
  · rw [flatten]
    exact Finset.nodup_toList _
  · intro v
    simp [flatten, vertices]

private theorem merge_at_heads {parts : List (List V)} (partition : IsPathPartition G parts)
    {p q : List V} (hp : p ∈ parts) (hq : q ∈ parts) (different : p ≠ q)
    {a b : V} (ha : a ∈ p.head?) (hb : b ∈ q.head?) (edge : G.Adj a b) :
    ∃ next, IsPathPartition G next ∧ next.length + 1 = parts.length := by
  classical
  have outside : q ∈ parts.erase p := (List.mem_erase_of_ne different.symm).mpr hq
  let rest := (parts.erase p).erase q
  have reorder : parts.Perm (p :: q :: rest) :=
    (List.perm_cons_erase hp).trans ((List.perm_cons_erase outside).cons p)
  have hc := partition_of_perm partition reorder
  let merged := p.reverse ++ q
  have flatOrder : (merged :: rest).flatten.Perm (p :: q :: rest).flatten := by
    simpa [merged, List.append_assoc] using (List.reverse_perm p).append_right (q ++ rest.flatten)
  refine ⟨merged :: rest, ⟨?_, flatOrder.nodup_iff.mpr hc.2.1,
    fun v => flatOrder.mem_iff.mpr (hc.2.2 v)⟩, ?_⟩
  · intro path hpath
    rcases List.mem_cons.mp hpath with rfl | inRest
    · refine ⟨by simp [merged, (partition.1 p hp).1], List.isChain_append.mpr ⟨?_, (partition.1 q hq).2, ?_⟩⟩
      · apply List.isChain_reverse.mpr
        exact (partition.1 p hp).2.imp (fun x y h => h.symm)
      · intro x hx y hy
        rw [List.getLast?_reverse] at hx
        have xa : x = a := Option.mem_unique hx ha
        have yb : y = b := Option.mem_unique hy hb
        simpa [xa, yb] using edge
    · exact hc.1 path (by simp [inRest])
  · simpa [rest, Nat.add_assoc] using reorder.length_eq.symm

private theorem partition_size_eq [Fintype V] {parts : List (List V)}
    (partition : IsPathPartition G parts) : parts.flatten.length = Fintype.card V := by
  classical
  have hall : parts.flatten.toFinset = (Finset.univ : Finset V) := by
    ext v
    simp [partition.2.2 v]
  rw [← List.toFinset_card_of_nodup partition.2.1, hall, Finset.card_univ]

private theorem independence_controls_partition [Fintype V] {q : ℕ}
    (bound : ∀ a : Fin (q + 1) → V, Function.Injective a →
      ∃ i j, i ≠ j ∧ G.Adj (a i) (a j)) :
    ∃ parts, IsPathPartition G parts ∧ parts.length ≤ q := by
  classical
  have existsCount : ∃ k, ∃ parts, IsPathPartition G parts ∧ parts.length = k := by
    obtain ⟨parts, cover⟩ := singleton_partition (G := G)
    exact ⟨parts.length, parts, cover, rfl⟩
  obtain ⟨parts, cover, count⟩ := Nat.find_spec existsCount
  refine ⟨parts, cover, ?_⟩
  by_contra! exceeds
  let choosePath (i : Fin (q + 1)) : Fin parts.length := ⟨i, by omega⟩
  let path (i : Fin (q + 1)) := parts.get (choosePath i)
  have valid (i : Fin (q + 1)) := cover.1 (path i) (parts.get_mem (choosePath i))
  let endpoint (i : Fin (q + 1)) := (path i).head (valid i).1
  have headMem (i : Fin (q + 1)) : endpoint i ∈ path i := List.head_mem (valid i).1
  have headOpt (i : Fin (q + 1)) : endpoint i ∈ (path i).head? := by
    simp [endpoint, List.head?_eq_some_head (valid i).1]
  have apart {i j : Fin (q + 1)} (ne : i ≠ j) : (path i).Disjoint (path j) := by
    have disjoint := (List.nodup_flatten.mp cover.2.1).2
    rcases lt_or_gt_of_ne ne with less | more
    · exact List.pairwise_iff_get.mp disjoint _ _ less
    · exact (List.pairwise_iff_get.mp disjoint _ _ more).symm
  have endpointInj : Function.Injective endpoint := by
    intro i j eq
    by_contra ne
    exact apart ne (headMem i) (eq ▸ headMem j)
  obtain ⟨i, j, ne, edge⟩ := bound endpoint endpointInj
  have distinct : path i ≠ path j := by
    intro eq
    exact apart ne (headMem i) (eq ▸ headMem i)
  obtain ⟨next, validNext, shorter⟩ := merge_at_heads cover (parts.get_mem (choosePath i))
    (parts.get_mem (choosePath j)) distinct (headOpt i) (headOpt j) edge
  have minimal := Nat.find_min' existsCount (show ∃ p, IsPathPartition G p ∧ p.length = next.length from
    ⟨next, validNext, rfl⟩)
  omega

private theorem split_path [Fintype V] {parts : List (List V)}
    (partition : IsPathPartition G parts) (smaller : parts.length < Fintype.card V) :
    ∃ next, IsPathPartition G next ∧ next.length = parts.length + 1 := by
  classical
  have existsLong : ∃ p ∈ parts, 2 ≤ p.length := by
    by_contra! no
    have sum := List.sum_le_sum (l := parts) (f := List.length) (g := fun _ => (1 : Nat))
      (fun p hp => by have := no p hp; omega)
    simp [← List.length_flatten, partition_size_eq partition] at sum
    omega
  obtain ⟨path, inParts, long⟩ := existsLong
  cases path with
  | nil => simp at long
  | cons a p =>
    let rest := parts.erase (a :: p)
    have order : parts.Perm ((a :: p) :: rest) := List.perm_cons_erase inParts
    have old := partition_of_perm partition order
    have tailNonempty : p ≠ [] := by
      rintro rfl
      simp at long
    have flatSame : ([a] :: p :: rest).flatten = ((a :: p) :: rest).flatten := rfl
    refine ⟨[a] :: p :: rest, ⟨?_, flatSame ▸ old.2⟩, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨tailNonempty, (partition.1 _ inParts).2.of_cons⟩
        · exact old.1 q (by simp [hq])
    · simpa using order.length_eq.symm

private theorem partition_into_paths [Fintype V] {q : ℕ} (order : q ≤ Fintype.card V)
    (bound : ∀ a : Fin (q + 1) → V, Function.Injective a → ∃ i j, i ≠ j ∧ G.Adj (a i) (a j)) :
    ∃ parts, IsPathPartition G parts ∧ parts.length = q := by
  obtain ⟨parts, cover, size⟩ := independence_controls_partition (G := G) bound
  have grow (gap : Nat) : ∀ (p : List (List V)), IsPathPartition G p → p.length + gap = q →
      ∃ next, IsPathPartition G next ∧ next.length = q := by
    induction gap with
    | zero => intro p hp h; exact ⟨p, hp, by simpa using h⟩
    | succ n ih =>
      intro p hp h
      obtain ⟨next, hn, nextLen⟩ := split_path hp (by omega)
      exact ih next hn (by omega)
  exact grow (q - parts.length) parts cover (by omega)

/-- The square-root deadline holds when the independence number is at most
one plus half of the positive maximum delay. -/
theorem burningNumber_le_of_bounded_independence [Fintype V] {w : V → ℕ} {m : ℕ}
    (connected : G.Connected)
    (positive : 0 < maximumDelay w) (wide : 2 * m ≤ maximumDelay w)
    (bound : ∀ a : Fin (m + 2) → V, Function.Injective a →
      ∃ i j, i ≠ j ∧ G.Adj (a i) (a j)) :
    burningNumber G w connected ≤ ⌈Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)⌉₊ := by
  classical
  by_cases order : m + 1 ≤ Fintype.card V
  · obtain ⟨parts, cover, size⟩ := partition_into_paths (G := G) order bound
    let index (i : Fin (m + 1)) : Fin parts.length := Fin.cast size.symm i
    let p (i : Fin (m + 1)) := parts.get (index i)
    have valid (i : Fin (m + 1)) := cover.1 (p i) (parts.get_mem (index i))
    let paths (i : Fin (m + 1)) := SimpleGraph.Walk.ofSupport (p i) (valid i).1 (valid i).2
    have supp (i : Fin (m + 1)) : (paths i).support = p i := SimpleGraph.Walk.support_ofSupport (valid i).1 (valid i).2
    have facts := List.nodup_flatten.mp cover.2.1
    apply burningNumber_le_exact_of_disjoint_covering_paths connected positive wide
      (fun v => Finset.le_sup (f := w) (Finset.mem_univ v)) paths
    · intro i
      exact .mk' (by rw [supp]; exact facts.1 _ (parts.get_mem (index i)))
    · intro i j ne v hv
      rw [supp] at hv ⊢
      have hpair := List.pairwise_iff_get.mp facts.2
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hpair (index i) (index j) lt hv
      · exact (hpair (index j) (index i) gt).symm hv
    · intro v
      obtain ⟨block, inParts, inBlock⟩ := List.mem_flatten.mp (cover.2.2 v)
      obtain ⟨j, eq⟩ := List.mem_iff_get.mp inParts
      refine ⟨Fin.cast size j, ?_⟩
      rw [supp]
      change v ∈ parts.get (index (Fin.cast size j))
      have castBack : index (Fin.cast size j) = j := by simp [index]
      rw [castBack, eq]
      exact inBlock
  · let n := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let S : Calendar V := fun t => if h : t < n then some (e.symm ⟨t,h⟩) else none
    have hcast : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * maximumDelay w) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      have small : (n : ℝ) ≤ (maximumDelay w : ℝ) := by
        exact_mod_cast (show n ≤ maximumDelay w by dsimp [n]; omega)
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr small)]
    have ht : n ≤ ⌈Real.sqrt ((n : ℝ) * maximumDelay w)⌉₊ := by
      exact_mod_cast hcast.trans (Nat.le_ceil _)
    apply (burningNumber_isLeast G w connected).2
    apply (completes_iff_legal_completes G w _).mp
    refine ⟨S, fun v => ?_⟩
    exact .source (t := (e v).val) (by simp [S, (e v).isLt]) (lt_of_lt_of_le (e v).isLt ht)

end YuWeightedBurning

#print axioms YuWeightedBurning.burningNumber_le_of_bounded_independence
