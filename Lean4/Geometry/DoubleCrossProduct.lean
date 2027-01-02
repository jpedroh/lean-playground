import Lean4.Geometry.Vec3
import Lean4.Geometry.DotProduct
import Lean4.Geometry.CrossProduct
import Lean4.Geometry.ScalarTripleProduct

def Vec3.doubleCrossProduct (u v w : Vec3) : Vec3 :=
  Vec3.crossProduct u (Vec3.crossProduct v w)

theorem doubleCrossProduct_eq_linearCombination (u v w : Vec3)
    : Vec3.doubleCrossProduct u v w
      = Vec3.sub (Vec3.smul (Vec3.dot u w) v) (Vec3.smul (Vec3.dot u v) w) := by
  unfold Vec3.doubleCrossProduct Vec3.crossProduct Vec3.smul Vec3.dot Vec3.sub
  ring

theorem doubleCrossProduct_coplanarity (u v w : Vec3)
    (h : Vec3.crossProduct v w ≠ Vec3.zero)
    : Vec3.IsCoplanar (Vec3.doubleCrossProduct u v w) v w := by
  unfold Vec3.IsCoplanar
  use Vec3.crossProduct v w
  constructor
  · exact h
  · constructor
    · unfold Vec3.doubleCrossProduct
      exact dot_crossProduct_self_right u (v.crossProduct w)
    · constructor
      · rw [dot_comm]
        exact dot_crossProduct_self_left v w
      · rw [dot_comm]
        exact dot_crossProduct_self_right v w
