import Lean4.Geometry.Vec3
import Lean4.Geometry.CrossProduct

def Vec3.scalarTripleProduct (u v w : Vec3) : ℝ :=
  dot u (v.crossProduct w)

theorem scalarTripleProduct_comm (u v w : Vec3)
    : Vec3.scalarTripleProduct u v w = Vec3.scalarTripleProduct v w u
      ∧ Vec3.scalarTripleProduct v w u = Vec3.scalarTripleProduct w u v := by
  unfold Vec3.scalarTripleProduct Vec3.dot Vec3.crossProduct
  constructor <;> ring

theorem scalarTripleProduct_swapFirstTwo (u v w : Vec3)
    : Vec3.scalarTripleProduct u v w = - Vec3.scalarTripleProduct v u w := by
  unfold Vec3.scalarTripleProduct Vec3.dot Vec3.crossProduct
  ring

theorem scalarTripleProduct_operationsComm (u v w : Vec3)
    : Vec3.dot u (Vec3.crossProduct v w) = Vec3.dot (Vec3.crossProduct u v) w := by
  unfold Vec3.dot Vec3.crossProduct
  ring

theorem scalarTripleProduct_additivity (u v w r : Vec3)
    : Vec3.scalarTripleProduct u v (w.add r)
      = Vec3.scalarTripleProduct u v w + Vec3.scalarTripleProduct u v r := by
  unfold Vec3.scalarTripleProduct Vec3.dot Vec3.crossProduct Vec3.add
  ring

theorem scalarTripleProduct_homogeneity (m : ℝ) (u v w : Vec3)
    : Vec3.scalarTripleProduct u v (w.smul m) = Vec3.scalarTripleProduct u (v.smul m) w
      ∧ Vec3.scalarTripleProduct u (v.smul m) w = Vec3.scalarTripleProduct (u.smul m) v w
      ∧ Vec3.scalarTripleProduct (u.smul m) v w = m * Vec3.scalarTripleProduct u v w := by
  unfold Vec3.scalarTripleProduct Vec3.dot Vec3.crossProduct Vec3.smul
  ring
  simp

theorem dot_crossProduct_self_left (u v : Vec3)
    : Vec3.dot u (Vec3.crossProduct u v) = 0 := by
  unfold Vec3.dot Vec3.crossProduct
  ring

theorem dot_crossProduct_self_right (u v : Vec3)
    : Vec3.dot v (Vec3.crossProduct u v) = 0 := by
  unfold Vec3.dot Vec3.crossProduct
  ring
