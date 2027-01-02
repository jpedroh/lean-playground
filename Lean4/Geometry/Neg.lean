import Lean4.Geometry.Vec3

theorem Vec3.neg_zero : Vec3.zero.neg = Vec3.zero := by
  unfold Vec3.zero Vec3.neg
  ring

theorem Vec3.neg_neg (v : Vec3) : Vec3.neg v.neg = v := by
  unfold Vec3.neg
  ring
