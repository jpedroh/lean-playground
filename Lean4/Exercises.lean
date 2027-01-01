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
