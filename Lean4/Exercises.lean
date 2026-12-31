import Lean4.Vec3
import Lean4.DotProduct
import Lean4.CrossProduct

theorem normSq_eq_of_sum_diff_orthogonal (u v : Vec3)
  (h : Vec3.IsOrthogonal (u.add v) (u.sub v)) :
  Vec3.normSq u = Vec3.normSq v := by
  unfold Vec3.normSq Vec3.IsOrthogonal at *
  rw [dot_add_sub] at h
  rw [sub_eq_zero] at h
  exact h

theorem orthogonal_add_right (u v w : Vec3)
  (hv : Vec3.IsOrthogonal u v)
  (hw : Vec3.IsOrthogonal u w) :
  Vec3.IsOrthogonal u (v.add w) := by
  unfold Vec3.IsOrthogonal at *
  rw [dot_add_right, hv, hw]
  ring

lemma neg_add''' (u v : Vec3) :
    Vec3.neg (u.add v) =
    (Vec3.neg u).add (Vec3.neg v) := by
  unfold Vec3.neg Vec3.add
  ring

theorem crossProduct_neg_right (u v : Vec3) :
    u.crossProduct v.neg = (u.crossProduct v).neg := by
  unfold Vec3.crossProduct Vec3.neg
  ring

lemma add_neutral_element (u : Vec3) :
  u.add Vec3.zero = u := by
  unfold Vec3.add Vec3.zero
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
    rw [hc, neg_add''', crossProduct_dist_right, crossProduct_self_neg, crossProduct_antisymm, crossProduct_neg_right, add_neutral_element]
  · have hc : a = Vec3.neg (Vec3.add b c) := by
      apply Vec3.ext <;>
        simp [Vec3.add, Vec3.neg, Vec3.zero] at h ⊢ <;>
        rcases h with ⟨hx, hy, hz⟩ <;>
        linarith
    rw [hc, neg_add''', crossProduct_dist_right, crossProduct_self_neg, crossProduct_antisymm, crossProduct_neg_right, add_neutral_element]

lemma sub_inverse (u : Vec3) :
  Vec3.sub Vec3.zero u = u.neg := by
  unfold Vec3.sub Vec3.zero Vec3.neg
  ring

lemma sub_neutral (u : Vec3) :
  Vec3.sub u Vec3.zero = u := by
  unfold Vec3.sub Vec3.zero
  ring

lemma vec3_neg_neg (u : Vec3) :
  Vec3.neg u.neg = u := by
  unfold Vec3.neg
  ring

theorem crossProduct_sum_sub_eq_two_smul (u v : Vec3) :
    Vec3.crossProduct (u.add v) (u.sub v) =
    Vec3.smul 2 (Vec3.crossProduct v u) := by
  rw [crossProduct_dist_left, crossProduct_dist_right_sub, crossProduct_self, sub_inverse, crossProduct_antisymm, vec3_neg_neg, crossProduct_dist_right_sub, crossProduct_self, sub_neutral]
  unfold Vec3.add Vec3.smul
  ring
