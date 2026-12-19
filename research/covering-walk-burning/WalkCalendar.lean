-- Adapted from the covering walk proof in Yu’s extremal constant draft.
import Legalization
import WalkCapacity

namespace YuWeightedBurning

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
variable {W : ℕ} {f : ℕ → V}

private theorem activeLater {S : Calendar V} {r d : ℕ} {v : V}
    (h : ActiveBy G w S r v) (hr : r ≤ d) : ActiveBy G w S d v := by
  cases h with
  | source h htime => exact .source h (htime.trans hr)
  | transmit h edge htime => exact .transmit h edge (htime.trans hr)

private theorem advanceForward (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) {S : Calendar V} {r : ℕ} (i d : ℕ)
    (h : ActiveBy G w S r (f i)) : ActiveBy G w S (r + d * W) (f (i + d)) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [show i + (d + 1) = (i + d) + 1 by omega, Nat.succ_mul, ← Nat.add_assoc]
    rcases steps (i + d) with same | edge
    · rw [← same]
      exact activeLater ih (by omega)
    · exact .transmit ih edge (Nat.add_le_add_left (delay _) _)

private theorem advanceBackward (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) {S : Calendar V} {r : ℕ} (i d : ℕ)
    (h : ActiveBy G w S r (f (i + d))) : ActiveBy G w S (r + d * W) (f i) := by
  induction d generalizing r with
  | zero => simpa using h
  | succ d ih =>
    have atPrevious : ActiveBy G w S (r + W) (f (i + d)) := by
      rw [show i + (d + 1) = (i + d) + 1 by omega] at h
      rcases steps (i + d) with same | edge
      · rw [same]
        exact activeLater h (by omega)
      · exact .transmit h edge.symm (Nat.add_le_add_left (delay _) _)
    have finish := ih atPrevious
    rwa [Nat.succ_mul, show r + (d * W + W) = r + W + d * W by omega]

theorem reach_of_center {S : Calendar V} {k j i center : ℕ}
    (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) (hj : j < k) (source : S (k - 1 - j) = some (f center))
    (lower : i ≤ center + j / W) (upper : center ≤ i + j / W) :
    ActiveBy G w S k (f i) := by
  let t := k - 1 - j
  have active : ActiveBy G w S (t + 1) (f center) := .source source le_rfl
  have budget : t + 1 + j / W * W ≤ k := by
    have := Nat.div_mul_le_self j W
    dsimp [t]
    omega
  by_cases forward : center ≤ i
  · have within : i - center ≤ j / W := by omega
    have reach := advanceForward steps delay center (i - center) active
    rw [Nat.add_sub_of_le forward] at reach
    exact activeLater reach ((Nat.add_le_add_left (Nat.mul_le_mul_right _ within) _).trans budget)
  · have within : center - i ≤ j / W := by omega
    have same : i + (center - i) = center := Nat.add_sub_of_le (by omega)
    have reach := advanceBackward steps delay i (center - i) (same.symm ▸ active)
    exact activeLater reach ((Nat.add_le_add_left (Nat.mul_le_mul_right _ within) _).trans budget)

/-- A walk with at most the available number of positions supplies a burning calendar. -/
theorem legal_calendar_of_coveringWalk
    (f : ℕ → V) (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) {m k : ℕ} (covers : ∀ v, ∃ i < m, f i = v)
    (capacity : m ≤ walkCapacity W k) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  let S : Calendar V := fun t =>
    some (f (walkCapacity W (k - 1 - t) + (k - 1 - t) / W))
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨i, hi, rfl⟩ := covers v
  obtain ⟨j, hj, lower, upper⟩ := exists_covering_interval W k i (hi.trans_le capacity)
  let center := walkCapacity W j + j / W
  rw [walkCapacity_succ] at upper
  refine reach_of_center (center := center) steps delay hj ?_ ?_ ?_
  · have flip : k - 1 - (k - 1 - j) = j := by omega
    simp [S, flip, center]
  · dsimp [center]
    omega
  · dsimp [center]
    omega

end YuWeightedBurning
