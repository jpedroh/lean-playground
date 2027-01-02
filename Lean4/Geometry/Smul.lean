import Lean4.Geometry.Vec3

theorem Vec3.smul_assoc (a b : ℝ) (v : Vec3)
    : Vec3.smul a (Vec3.smul b v) = Vec3.smul (a * b) v := by
  unfold Vec3.smul
  ext <;> ring

theorem Vec3.smul_scalar_dist (a b : ℝ) (v : Vec3)
    : Vec3.smul (a + b) v = Vec3.add (Vec3.smul a v) (Vec3.smul b v) := by
  unfold Vec3.smul Vec3.add
  ext <;> ring

theorem Vec3.smul_vectors_dist (a : ℝ) (u v : Vec3)
    : Vec3.smul a (Vec3.add u v) = Vec3.add (Vec3.smul a u) (Vec3.smul a v) := by
  unfold Vec3.smul Vec3.add
  ext <;> ring

theorem Vec3.smul_identity (v : Vec3): Vec3.smul 1 v = v := by
  unfold Vec3.smul
  ext <;> ring
