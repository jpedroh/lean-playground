import Lean4.Vec3
import Lean4.Add

theorem Vec3.dotProduct_non_negative (u : Vec3) :
  u.dot u ≥ 0 := by
  unfold Vec3.dot
  have hx : 0 ≤ u.x * u.x := mul_self_nonneg u.x
  have hy : 0 ≤ u.y * u.y := mul_self_nonneg u.y
  have hz : 0 ≤ u.z * u.z := mul_self_nonneg u.z
  nlinarith

theorem Vec3.dotProduct_self_eq_zero_iff (u : Vec3) :
  u = ⟨0, 0, 0⟩ ↔ u.dot u = 0 := by
  constructor
  · intro h
    unfold Vec3.dot
    rw [h]
    ring
  · intro h
    unfold Vec3.dot at h
    have hx : 0 ≤ u.x * u.x := mul_self_nonneg u.x
    have hy : 0 ≤ u.y * u.y := mul_self_nonneg u.y
    have hz : 0 ≤ u.z * u.z := mul_self_nonneg u.z
    have hx0 : u.x * u.x = 0 := by nlinarith
    have hy0 : u.y * u.y = 0 := by nlinarith
    have hz0 : u.z * u.z = 0 := by nlinarith
    have hx' : u.x = 0 := mul_self_eq_zero.mp hx0
    have hy' : u.y = 0 := mul_self_eq_zero.mp hy0
    have hz' : u.z = 0 := mul_self_eq_zero.mp hz0
    cases u with
    | mk x y z => simp_all

theorem Vec3.dotProduct_comm (u v : Vec3) :
  u.dot v = v.dot u := by
    unfold Vec3.dot
    ring

theorem Vec3.dotProduct_add_right (u v w : Vec3) :
  u.dot (Vec3.add v w) =
  u.dot v + u.dot w := by
    unfold Vec3.dot Vec3.add
    ring

theorem Vec3.dotProduct_add_left (u v w : Vec3) :
  Vec3.dot (Vec3.add v w) u =
  Vec3.dot u v + Vec3.dot u w := by
    unfold Vec3.dot Vec3.add
    ring

theorem dot_smul_left (m : ℝ) (u v : Vec3) :
  (Vec3.smul m u).dot v = m * u.dot v := by
  unfold Vec3.dot Vec3.smul
  ring

theorem dot_smul_right (m : ℝ) (u v : Vec3) :
  u.dot (Vec3.smul m v) = m * u.dot v := by
  unfold Vec3.dot Vec3.smul
  ring

theorem u_dot_u_normSq (u : Vec3) :
  u.dot u = u.normSq := by
  unfold Vec3.normSq Vec3.dot
  ring

theorem normSq_add (u v : Vec3) :
    Vec3.normSq (Vec3.add u v) =
    Vec3.normSq u + 2 * Vec3.dot u v + Vec3.normSq v := by
  unfold Vec3.add Vec3.normSq Vec3.dot
  ring

theorem Vec3.dotProduct_negative (u v : Vec3):
  Vec3.dot u v.neg = - Vec3.dot u v := by
  unfold Vec3.dot Vec3.neg
  ring

theorem Vec3.dotProduct_add_sub (u v : Vec3) :
    Vec3.dot (Vec3.add u v) (Vec3.sub u v) =
    Vec3.normSq u - Vec3.normSq v := by
  simp only [Vec3.sub, Vec3.dotProduct_add_left, Vec3.normSq, Vec3.dotProduct_negative]
  rw [Vec3.dotProduct_comm v u]
  ring

theorem cosAngle_eq_zero_of_dot_eq_zero
    (u v : Vec3)
    (hu : u ≠ Vec3.zero)
    (hv : v ≠ Vec3.zero)
    (h : Vec3.dot u v = 0) :
    Vec3.cosAngle u v hu hv = 0 := by
  unfold Vec3.cosAngle
  rw [h]
  simp

theorem cosAngle_sq (u v : Vec3)
    (hu : u ≠ Vec3.zero) (hv : v ≠ Vec3.zero) :
    (Vec3.cosAngle u v hu hv)^2 =
    (Vec3.dot u v)^2 / (Vec3.norm u * Vec3.norm v)^2 := by
  unfold Vec3.cosAngle Vec3.norm Vec3.normSq Vec3.dot
  ring

lemma Vec3.dot_neg_right (u v : Vec3) :
  Vec3.dot u v.neg = - (Vec3.dot u v) := by
  unfold Vec3.dot Vec3.neg
  ring

theorem Vec3.normSq_parallelogram (u v : Vec3) :
  Vec3.normSq (Vec3.add u v) + Vec3.normSq (Vec3.sub u v) = 2 * Vec3.normSq u + 2 * Vec3.normSq v := by
    simp [Vec3.normSq, Vec3.sub, Vec3.dotProduct_add_right, Vec3.dotProduct_add_left, Vec3.dot_neg_right]
    ring
