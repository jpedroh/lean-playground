import Lean4.Vec3
import Lean4.DotProduct
import Lean4.CrossProduct
import Lean4.Add
import Lean4.Neg

theorem normSq_eq_of_sum_diff_orthogonal (u v : Vec3)
  (h : Vec3.IsOrthogonal (u.add v) (u.sub v)) :
  Vec3.normSq u = Vec3.normSq v := by
  unfold Vec3.normSq Vec3.IsOrthogonal at *
  rw [Vec3.dotProduct_add_sub] at h
  rw [sub_eq_zero] at h
  exact h

theorem orthogonal_add_right (u v w : Vec3)
  (hv : Vec3.IsOrthogonal u v)
  (hw : Vec3.IsOrthogonal u w) :
  Vec3.IsOrthogonal u (v.add w) := by
  unfold Vec3.IsOrthogonal at *
  rw [Vec3.dotProduct_add_right, hv, hw]
  ring

theorem crossProduct_neg_right (u v : Vec3) :
    u.crossProduct v.neg = (u.crossProduct v).neg := by
  unfold Vec3.crossProduct Vec3.neg
  ring

theorem crossProduct_cyclic_eq (a b c : Vec3)
    (h : (a.add b).add c = Vec3.zero) :
    Vec3.crossProduct a b = Vec3.crossProduct b c ∧
    Vec3.crossProduct b c = Vec3.crossProduct c a := by
  constructor
  · have hc : c = Vec3.neg (Vec3.add a b) := by
      apply Vec3.ext <;>
        simp [Vec3.add, Vec3.neg, Vec3.zero] at h ⊢ <;>
        rcases h with ⟨hx, hy, hz⟩ <;>
        linarith
    rw [hc, Vec3.add_negative, crossProduct_dist_right, crossProduct_self_neg, crossProduct_antisymm, crossProduct_neg_right, Vec3.add_zero]
  · have hc : a = Vec3.neg (Vec3.add b c) := by
      apply Vec3.ext <;>
        simp [Vec3.add, Vec3.neg, Vec3.zero] at h ⊢ <;>
        rcases h with ⟨hx, hy, hz⟩ <;>
        linarith
    rw [hc, Vec3.add_negative, crossProduct_dist_right, crossProduct_self_neg, crossProduct_antisymm, crossProduct_neg_right, Vec3.add_zero]

lemma sub_inverse (u : Vec3) :
  Vec3.sub Vec3.zero u = u.neg := by
  unfold Vec3.sub Vec3.zero Vec3.add Vec3.neg
  ring

theorem crossProduct_sum_sub_eq_two_smul (u v : Vec3) :
    Vec3.crossProduct (u.add v) (u.sub v) =
    Vec3.smul 2 (Vec3.crossProduct v u) := by
  rw [crossProduct_dist_left, crossProduct_dist_right_sub, crossProduct_self]
  rw [Vec3.sub, Vec3.zero_add]
  rw [crossProduct_antisymm, Vec3.neg_neg, crossProduct_dist_right_sub, crossProduct_self]
  simp only [Vec3.sub, Vec3.neg_zero, Vec3.add_zero]
  unfold Vec3.add Vec3.smul
  ring

theorem Vec3.dot_smul_right (v u : Vec3) (r : ℝ) :
    Vec3.dot v (Vec3.smul r u) =
    r * Vec3.dot v u := by
  unfold Vec3.dot Vec3.smul
  ring

theorem Vec3.dot_self_pos (u : Vec3)
    (h : u ≠ Vec3.zero) :
    0 < u.dot u := by
  unfold Vec3.dot Vec3.zero at *
  have hnonneg := Vec3.dotProduct_non_negative u
  rcases ne_or_eq u.x 0 with hx | hx
  · have hxpos : 0 < u.x * u.x := mul_self_pos.mpr hx
    nlinarith
  · rcases ne_or_eq u.y 0 with hy | hy
    · have hypos : 0 < u.y * u.y := mul_self_pos.mpr hy
      nlinarith
    · have hz : u.z ≠ 0 := by
        intro hz
        apply h
        apply Vec3.ext <;> assumption
      have hzpos : 0 < u.z * u.z := mul_self_pos.mpr hz
      nlinarith

theorem Vec3.dot_self_ne_zero (v : Vec3)
    (h : v ≠ Vec3.zero) :
    Vec3.dot v v ≠ 0 := by
  exact ne_of_gt (Vec3.dot_self_pos v h)

theorem Vec3.projection_orthogonal (u v : Vec3)
    (h : v ≠ Vec3.zero) :
    Vec3.dot
      (Vec3.sub u
        (Vec3.smul
          (Vec3.dot u v / Vec3.normSq v) v))
      v = 0 := by
  simp only [Vec3.normSq, Vec3.sub, Vec3.dotProduct_add_left, Vec3.dotProduct_negative, Vec3.dot_smul_right, Vec3.dotProduct_comm v u]
  have hv_ne : Vec3.dot v v ≠ 0 :=
    Vec3.dot_self_ne_zero v h
  rw [div_mul_cancel₀ _ hv_ne]
  ring

theorem Vec3.pythagorean (u v : Vec3)
    (h : Vec3.dot u v = 0) :
    Vec3.normSq (Vec3.add u v) =
    Vec3.normSq u + Vec3.normSq v := by
  simp only [Vec3.normSq, Vec3.dotProduct_add_left, Vec3.dotProduct_comm v u]
  rw [h]
  ring

lemma Vec3.dotProduct_double_neg (u v : Vec3) :
  Vec3.dot u.neg v.neg = Vec3.dot u v := by
  unfold Vec3.dot Vec3.neg
  ring

theorem Vec3.law_of_cosines (u v : Vec3) :
    Vec3.normSq (Vec3.sub u v) =
    Vec3.normSq u + Vec3.normSq v -
      2 * Vec3.dot u v := by
  simp only [Vec3.normSq, Vec3.sub, Vec3.dotProduct_add_left, Vec3.dotProduct_double_neg, Vec3.dotProduct_comm v.neg u, Vec3.dot_neg_right u v]
  ring
