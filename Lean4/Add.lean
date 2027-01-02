import Lean4.Vec3

theorem Vec3.add_comm (u v : Vec3) :
  u.add v = v.add u := by
  unfold Vec3.add
  ext <;> ring

@[simp]
theorem Vec3.add_assoc (u v w : Vec3) :
  (u.add v).add w = u.add (v.add w) := by
  unfold Vec3.add
  ext <;> ring

theorem Vec3.add_zero (v : Vec3) :
    v.add Vec3.zero = v := by
  unfold Vec3.add Vec3.zero
  ring

theorem Vec3.zero_add (v : Vec3) :
    Vec3.zero.add v = v := by
  unfold Vec3.add Vec3.zero
  ring

theorem Vec3.add_inverse (v : Vec3) :
    v.add (Vec3.neg v) = Vec3.zero := by
  unfold Vec3.add Vec3.neg Vec3.zero
  ring

theorem Vec3.inverse_add (v : Vec3) :
    (Vec3.neg v).add v = Vec3.zero := by
  unfold Vec3.add Vec3.neg Vec3.zero
  ring

theorem Vec3.add_negative (u v : Vec3) :
    Vec3.neg (u.add v) =
    (Vec3.neg u).add (Vec3.neg v) := by
  unfold Vec3.neg Vec3.add
  ring

theorem Vec3.add_neg_cancel (u : Vec3) :
    u.add u.neg = Vec3.zero := by
  unfold Vec3.neg Vec3.add Vec3.zero
  ring
