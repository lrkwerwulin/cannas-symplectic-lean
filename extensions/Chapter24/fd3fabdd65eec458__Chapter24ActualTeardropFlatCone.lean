import CannasHarness.Chapter24WeightedRealSliceQuotient
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The exact flat metric cone on the original positive-pivot disk (weights k,1).
Its metric is the Euclidean metric of the surviving complex coordinate modulo the
actual finite residual action. It is not the quotient of the induced ellipsoid metric. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace CannasHarness.Chapter24ActualTeardropFlatCone
open Set
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24WeightedNegativeLevelSlice Chapter24WeightedRealSliceQuotient

abbrev wts (k : ℕ) : Fin 2 → ℕ := ![k,1]
def period (k : ℕ) : ℝ := 2 * Real.pi / (k : ℝ)
def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
abbrev H (k : ℕ) := RealResidual (wts k) 0

private theorem kn (k : ℕ) (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) :=
  by exact_mod_cast (show 0 < k by omega)

theorem period_pos (k : ℕ) (hk : 2 ≤ k) : 0 < period k :=
  div_pos (by positivity) (kn k hk)

private theorem period_mul (k : ℕ) (hk : 2 ≤ k) : period k * (k : ℝ) = 2 * Real.pi :=
  div_mul_cancel₀ _ (kn k hk).ne'

private theorem period_half_le_pi (k : ℕ) (hk : 2 ≤ k) : period k / 2 ≤ Real.pi := by
  have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have he : period k ≤ 2 * Real.pi := (div_le_iff₀ (kn k hk)).2 (by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 * Real.pi by positivity) (sub_nonneg.2 h1)])
  linarith

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by simp [phase, Complex.norm_exp]

private theorem phase_add (t s : ℝ) : phase (t+s) = phase t * phase s := by
  simp [phase,add_mul,Complex.exp_add]

private theorem phase_conj (t : ℝ) : star (phase t) = phase (-t) := by
  rw [phase, Complex.star_def, ← Complex.exp_conj, phase]
  congr 1
  simp [Complex.conj_I]

private theorem phase_re (t : ℝ) : (phase t).re = Real.cos t := by
  simp [phase, Complex.exp_re]

private theorem period_cast_shift (p x : ℝ) (m : ℤ) :
    ((x - (m : ℝ) * p : ℝ) : AddCircle p) = (x : AddCircle p) := by
  rw [AddCircle.coe_sub]
  have hy : (((m : ℝ) * p : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨m,by simp [zsmul_eq_mul]⟩
  rw [hy, sub_zero]

private theorem norm_angle_cos_bound (k : ℕ) (hk : 2 ≤ k) (d : ℝ) (m : ℤ) :
    Real.cos (d - (m : ℝ) * period k) ≤ Real.cos ‖(d : AddCircle (period k))‖ := by
  let t := d - (m : ℝ) * period k
  let n := round ((2 * Real.pi)⁻¹ * t)
  let b := t - (n : ℝ) * (2 * Real.pi)
  have he : (b : AddCircle (period k)) = (d : AddCircle (period k)) := by
    change ((t - (n : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (period k)) = _
    rw [← period_mul k hk, show (n : ℝ) * (period k * (k : ℝ)) =
      (((n * (k : ℤ)) : ℤ) : ℝ) * period k by push_cast; ring,
      period_cast_shift, period_cast_shift]
  have hb : |b| ≤ Real.pi := by
    have h := AddCircle.norm_le_half_period (p := 2 * Real.pi)
      (x := (t : AddCircle (2 * Real.pi))) (by positivity)
    rw [AddCircle.norm_eq] at h
    have hr : |2 * Real.pi| / 2 = Real.pi := by
      rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)]; ring
    rwa [hr] at h
  have hle : ‖(d : AddCircle (period k))‖ ≤ |b| := by
    rw [← he, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (norm_nonneg (d : AddCircle (period k))) hb hle
  rw [Real.cos_abs, show Real.cos b = Real.cos t from Real.cos_sub_int_mul_two_pi t n] at hcos
  exact hcos

private def nearest (p x : ℝ) : ℤ := round (p⁻¹ * x)

private theorem cos_nearest (p x : ℝ) :
    Real.cos (x - (nearest p x : ℝ) * p) = Real.cos ‖(x : AddCircle p)‖ := by
  rw [AddCircle.norm_eq,Real.cos_abs]
  rfl

/-- Law of cosines in the actual surviving complex coordinate. -/
theorem chord_sq (r s a b : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist ((r : ℂ) * phase a) ((s : ℂ) * phase b) ^ 2 =
      r^2 + s^2 - 2*r*s*Real.cos (a-b) := by
  rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    norm_mul,norm_mul,phase_norm,phase_norm,mul_one,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
  have h : ((r : ℂ) * phase a * star ((s : ℂ) * phase b)).re = r*s*Real.cos (a-b) := by
    rw [star_mul,phase_conj,Complex.star_def,Complex.conj_ofReal]
    rw [show (r : ℂ) * phase a * (phase (-b) * (s : ℂ)) =
      ((r*s : ℝ) : ℂ) * (phase a * phase (-b)) by push_cast; ring]
    rw [← phase_add, ← sub_eq_add_neg,Complex.re_ofReal_mul,phase_re]
  change r^2+s^2-2*((r:ℂ)*phase a*star ((s:ℂ)*phase b)).re = _
  rw [h]
  ring

theorem phase_mul_polar (r t a : ℝ) :
    phase t * ((r : ℂ) * phase a) = (r : ℂ) * phase (t+a) := by
  rw [phase_add]
  ring

abbrev ActualSlice (k : ℕ) (ξ : ℝ) := PivotSlice (wts k) 0 ξ

def coord (k : ℕ) (ξ : ℝ) (x : ActualSlice k ξ) : ℂ := x.val.val 1

private def remainingIndex : {j : Fin 2 // j ≠ 0} := ⟨1,by decide⟩

private theorem index_eq (j : {j : Fin 2 // j ≠ 0}) : j = remainingIndex := by
  apply Subtype.ext
  apply Fin.ext
  change j.val.val = 1
  have hn : j.val.val ≠ 0 := fun h => j.property (Fin.ext h)
  have hlt := j.val.isLt
  omega

theorem coord_injective (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) : Function.Injective (coord k ξ) := by
  have hp : 0 < wts k 0 := by simp [wts]; omega
  intro x y he
  apply (openEllipsoidHomeomorphSlice (wts k) 0 ξ hp).symm.injective
  apply Subtype.ext
  funext j
  rw [index_eq j]
  exact he

/-- The whole chart domain, expressed in its actual surviving complex coordinate. -/
theorem exists_slice_coord (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (z : ℂ) :
    (∃ x : ActualSlice k ξ, coord k ξ x = z) ↔ ‖z‖^2 < -2*ξ := by
  have hp : 0 < wts k 0 := by simp [wts]; omega
  let u : Remaining (0 : Fin 2) := fun _ => z
  have hE : transverseEnergy (wts k) 0 u = ‖z‖^2 := by
    unfold transverseEnergy
    rw [show Finset.univ = {remainingIndex} by
      ext j; simp [index_eq j], Finset.sum_singleton]
    simp [u,remainingIndex,wts]
  constructor
  · rintro ⟨x,hx⟩
    let v := erasePivot (wts k) 0 ξ hp x
    have hVU : v.val = u := by
      funext j
      rw [index_eq j]
      exact hx
    have hV := v.property
    change transverseEnergy (wts k) 0 v.val < -2*ξ at hV
    rwa [hVU,hE] at hV
  · intro hz
    let v : openEllipsoid (wts k) 0 ξ := ⟨u,show transverseEnergy (wts k) 0 u < -2*ξ by rwa [hE]⟩
    refine ⟨fillPivot (wts k) 0 ξ hp v,?_⟩
    change putPivot (0 : Fin 2) (pivotRadius (wts k) 0 ξ v.val : ℂ) v.val 1 = z
    rw [putPivot_other _ _ (by decide : (1 : Fin 2) ≠ 0)]

/-- The actual residual phase subgroup as a set of all lifts by 2π/k. -/
theorem residual_exponent_lattice (k : ℕ) (hk : 2 ≤ k) (g : RadianGroup) :
    g ∈ H k ↔ ∃ m : ℤ, Multiplicative.toAdd g = ((m : ℝ)*period k : ℝ) := by
  change g ∈ (pivotPower (wts k 0)).ker ↔ _
  rw [show wts k 0 = k by simp [wts],MonoidHom.mem_ker]
  change (Multiplicative.ofAdd (k • Multiplicative.toAdd g) = Multiplicative.ofAdd (0 : Radian)) ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff]
  generalize Multiplicative.toAdd g = a
  refine QuotientAddGroup.induction_on a fun r => ?_
  have mult (m : ℤ) : (k : ℝ) * ((m : ℝ)*period k) = (m : ℝ)*(2*Real.pi) := by
    rw [mul_comm (k : ℝ),mul_assoc,period_mul k hk]
  constructor
  · intro ha
    rw [← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff] at ha
    obtain ⟨m,hm⟩ := ha
    rw [nsmul_eq_mul,zsmul_eq_mul] at hm
    have hv : r = (m : ℝ)*period k := by
      rw [← mul_right_inj' (kn k hk).ne', mult m]
      exact hm.symm
    exact ⟨m,congrArg (fun t : ℝ => (t : Radian)) hv⟩
  · rintro ⟨m,hm⟩
    rw [hm,← AddCircle.coe_nsmul,nsmul_eq_mul,mult m,AddCircle.coe_eq_zero_iff]
    exact ⟨m,by simp [zsmul_eq_mul]⟩

def phaseOf (k : ℕ) (g : H k) : ℂ := circlePhase (Multiplicative.toAdd g.val)

private theorem motion_coord (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0)
    (g : H k) (x : ActualSlice k ξ) :
    coord k ξ (residualMotion (wts k) 0 ξ hp g x) = phaseOf k g * coord k ξ x := by
  unfold coord
  rw [residualMotion_original]
  change circlePhase (wts k 1 • Multiplicative.toAdd g.val) * x.val.val 1 = _
  rw [show wts k 1 = 1 by simp [wts], one_nsmul]
  rfl

/-- Distances from one original slice point to the actual residual orbit of another. -/
def sliceOrbitDistances (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) : Set ℝ :=
  Set.range fun g : H k => dist (coord k ξ x) (coord k ξ (residualMotion (wts k) 0 ξ hp g y))

theorem slice_distances_eq_lattice (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) :
    sliceOrbitDistances k ξ hp x y =
      Set.range fun m : ℤ => dist (coord k ξ x) (phase ((m : ℝ)*period k) * coord k ξ y) := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨m,hm⟩ := (residual_exponent_lattice k hk g.val).1 g.property
    refine ⟨m,?_⟩
    change dist (coord k ξ x) (phase ((m:ℝ)*period k)*coord k ξ y) =
      dist (coord k ξ x) (coord k ξ (residualMotion (wts k) 0 ξ hp g y))
    rw [motion_coord,phaseOf,hm,circlePhase_cast,phase]
  · rintro ⟨m,rfl⟩
    let u : RadianGroup := Multiplicative.ofAdd ((((m : ℝ)*period k : ℝ) : Radian))
    let g : H k := ⟨u,(residual_exponent_lattice k hk u).2 ⟨m,rfl⟩⟩
    refine ⟨g,?_⟩
    change dist (coord k ξ x) (coord k ξ (residualMotion (wts k) 0 ξ hp g y)) =
      dist (coord k ξ x) (phase ((m:ℝ)*period k)*coord k ξ y)
    rw [motion_coord,phaseOf]
    change dist (coord k ξ x) (circlePhase ((((m:ℝ)*period k : ℝ) : Radian))*coord k ξ y) = _
    rw [circlePhase_cast,phase]

def coneDist (k : ℕ) (r s a b : ℝ) : ℝ :=
  Real.sqrt (r^2+s^2-2*r*s*Real.cos ‖((a-b : ℝ) : AddCircle (period k))‖)

/-- The shortest residual orbit chord is attained at the nearest real angle,
and is exactly the truncated flat cone distance with period 2π/k. -/
theorem actual_slice_cone_least (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) (r s a b : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : coord k ξ x = (r : ℂ)*phase a) (hy : coord k ξ y = (s : ℂ)*phase b) :
    IsLeast (sliceOrbitDistances k ξ hp x y) (coneDist k r s a b) := by
  rw [slice_distances_eq_lattice k ξ hk hp]
  let m₀ := nearest (period k) (a-b)
  have hv (m : ℤ) :
      dist (coord k ξ x) (phase ((m:ℝ)*period k)*coord k ξ y)^2 =
        r^2+s^2-2*r*s*Real.cos (a-b-(m : ℝ)*period k) := by
    rw [hx,hy,phase_mul_polar,chord_sq r s _ _ hr hs]
    rw [show a - ((m : ℝ) * period k + b) = a - b - (m : ℝ) * period k by ring]
  have hm₀ : dist (coord k ξ x) (phase ((m₀:ℝ)*period k)*coord k ξ y) =
      coneDist k r s a b := by
    have h := hv m₀
    rw [show Real.cos (a-b-(m₀ : ℝ)*period k) =
      Real.cos ‖((a-b : ℝ) : AddCircle (period k))‖ from cos_nearest _ _] at h
    rw [coneDist,← h,Real.sqrt_sq (dist_nonneg)]
  refine ⟨⟨m₀,hm₀⟩,?_⟩
  rintro _ ⟨m,rfl⟩
  have hc := norm_angle_cos_bound k hk (a-b) m
  have hsquare := hv m
  have hm := hv m₀
  rw [show Real.cos (a-b-(m₀ : ℝ)*period k) =
      Real.cos ‖((a-b : ℝ) : AddCircle (period k))‖ from cos_nearest _ _] at hm
  rw [← hm₀]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [hsquare,hm]
  nlinarith [mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hc)]

/-- The cone's angular link is the actual short-period radian circle. -/
theorem angular_diameter (k : ℕ) (hk : 2 ≤ k) :
    (∀ θ : AddCircle (period k), ‖θ‖ ≤ period k / 2) ∧
      ‖((period k / 2 : ℝ) : AddCircle (period k))‖ = period k / 2 ∧
      period k = 2*Real.pi/(k : ℝ) := by
  have h := period_pos k hk
  refine ⟨fun θ => ?_, ?_, rfl⟩
  · simpa only [abs_of_pos h] using AddCircle.norm_le_half_period (period k) (x := θ) h.ne'
  · simpa only [abs_of_pos h] using AddCircle.norm_half_period_eq (period k)

def sliceDistance (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0) (x y : ActualSlice k ξ) : ℝ :=
  sInf (sliceOrbitDistances k ξ hp x y)

theorem sliceDistance_isLeast (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) : IsLeast (sliceOrbitDistances k ξ hp x y) (sliceDistance k ξ hp x y) := by
  let v := coord k ξ x
  let w := coord k ξ y
  have h := actual_slice_cone_least k ξ hk hp x y ‖v‖ ‖w‖ v.arg w.arg
    (norm_nonneg _) (norm_nonneg _) (Complex.norm_mul_exp_arg_mul_I _).symm
    (Complex.norm_mul_exp_arg_mul_I _).symm
  rw [sliceDistance, h.csInf_eq]
  exact h

private theorem motion_dist (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0)
    (g : H k) (x y : ActualSlice k ξ) :
    dist (coord k ξ (residualMotion (wts k) 0 ξ hp g x))
      (coord k ξ (residualMotion (wts k) 0 ξ hp g y)) = dist (coord k ξ x) (coord k ξ y) := by
  rw [motion_coord,motion_coord,Complex.dist_eq,Complex.dist_eq,← mul_sub,norm_mul]
  simp [phaseOf,norm_circlePhase]

theorem sliceDistance_triangle (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y z : ActualSlice k ξ) :
    sliceDistance k ξ hp x z ≤ sliceDistance k ξ hp x y + sliceDistance k ξ hp y z := by
  letI := residualSliceAction (wts k) 0 ξ hp
  obtain ⟨g,hg⟩ := (sliceDistance_isLeast k ξ hk hp x y).1
  obtain ⟨h,hh⟩ := (sliceDistance_isLeast k ξ hk hp y z).1
  change dist (coord k ξ x) (coord k ξ (g • y)) = _ at hg
  change dist (coord k ξ y) (coord k ξ (h • z)) = _ at hh
  calc
    sliceDistance k ξ hp x z ≤ dist (coord k ξ x) (coord k ξ ((g*h) • z)) :=
      (sliceDistance_isLeast k ξ hk hp x z).2 ⟨g*h,rfl⟩
    _ ≤ dist (coord k ξ x) (coord k ξ (g • y)) +
          dist (coord k ξ (g • y)) (coord k ξ (g • (h • z))) := by
       rw [mul_smul]; exact dist_triangle _ _ _
    _ = sliceDistance k ξ hp x y + sliceDistance k ξ hp y z := by
       have hdist := motion_dist k ξ hp g y (h • z)
       change dist (coord k ξ (g • y)) (coord k ξ (g • (h • z))) = _ at hdist
       rw [hg,hdist,hh]

private theorem sliceDistance_swap_le (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) : sliceDistance k ξ hp y x ≤ sliceDistance k ξ hp x y := by
  letI := residualSliceAction (wts k) 0 ξ hp
  obtain ⟨g,hg⟩ := (sliceDistance_isLeast k ξ hk hp x y).1
  change dist (coord k ξ x) (coord k ξ (g • y)) = _ at hg
  calc
    sliceDistance k ξ hp y x ≤ dist (coord k ξ y) (coord k ξ (g⁻¹ • x)) :=
      (sliceDistance_isLeast k ξ hk hp y x).2 ⟨g⁻¹,rfl⟩
    _ = sliceDistance k ξ hp x y := by
      rw [← motion_dist k ξ hp g y (g⁻¹ • x)]
      change dist (coord k ξ (g • y)) (coord k ξ (g • (g⁻¹ • x))) = _
      rw [smul_inv_smul,dist_comm,hg]

theorem sliceDistance_symm (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) : sliceDistance k ξ hp x y = sliceDistance k ξ hp y x :=
  le_antisymm (sliceDistance_swap_le k ξ hk hp y x) (sliceDistance_swap_le k ξ hk hp x y)

theorem sliceDistance_zero_iff (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) : sliceDistance k ξ hp x y = 0 ↔
      slicePointInPatch (wts k) 0 ξ x = slicePointInPatch (wts k) 0 ξ y := by
  rw [slicePointInPatch_eq_iff _ _ _ hp]
  have hL := sliceDistance_isLeast k ξ hk hp x y
  constructor
  · intro hz
    obtain ⟨g,hg⟩ := hL.1
    exact ⟨g,coord_injective k ξ hk (dist_eq_zero.mp (hg.trans hz)).symm⟩
  · rintro ⟨g,rfl'⟩
    have hzero : (0 : ℝ) ∈ sliceOrbitDistances k ξ hp x y :=
      ⟨g, by
        change dist (coord k ξ x) (coord k ξ (residualMotion (wts k) 0 ξ hp g y)) = 0
        rw [rfl',dist_self]⟩
    have hle := hL.2 hzero
    obtain ⟨h,hh⟩ := hL.1
    exact le_antisymm hle (hh ▸ dist_nonneg)

private theorem sliceDistance_respects (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x x' y y' : ActualSlice k ξ)
    (hx : slicePointInPatch (wts k) 0 ξ x = slicePointInPatch (wts k) 0 ξ x')
    (hy : slicePointInPatch (wts k) 0 ξ y = slicePointInPatch (wts k) 0 ξ y') :
    sliceDistance k ξ hp x y = sliceDistance k ξ hp x' y' := by
  have h1 := (sliceDistance_zero_iff k ξ hk hp x x').2 hx
  have h2 := (sliceDistance_zero_iff k ξ hk hp y' y).2 hy.symm
  have h3 := (sliceDistance_zero_iff k ξ hk hp x' x).2 hx.symm
  have h4 := (sliceDistance_zero_iff k ξ hk hp y y').2 hy
  have tr := sliceDistance_triangle k ξ hk hp
  apply le_antisymm
  · linarith [tr x x' y,tr x' y' y]
  · linarith [tr x' x y',tr x y y']

private theorem patch_has_rep (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0)
    (p : realLevelPatch (wts k) 0 ξ) :
    ∃ x : ActualSlice k ξ, slicePointInPatch (wts k) 0 ξ x = p := by
  obtain ⟨q,rfl⟩ := sliceToRealPatch_surjective (wts k) 0 ξ hp p
  letI := residualSliceAction (wts k) 0 ξ hp
  refine Quotient.inductionOn q (fun x => ⟨x,rfl⟩)

private def pick (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0)
    (p : realLevelPatch (wts k) 0 ξ) : ActualSlice k ξ :=
  Classical.choose (patch_has_rep k ξ hp p)

/-- A metric on the literal original open reduced patch, not on a replacement quotient.
It is defined by the Euclidean norm of the surviving complex coordinate only. -/
def actualFlatDistance (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0)
    (p q : realLevelPatch (wts k) 0 ξ) : ℝ :=
  sliceDistance k ξ hp (pick k ξ hp p) (pick k ξ hp q)

theorem actualFlatDistance_representatives (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) :
    actualFlatDistance k ξ hp (slicePointInPatch (wts k) 0 ξ x)
      (slicePointInPatch (wts k) 0 ξ y) = sliceDistance k ξ hp x y := by
  unfold actualFlatDistance
  apply sliceDistance_respects k ξ hk hp
  · exact Classical.choose_spec (patch_has_rep k ξ hp _)
  · exact Classical.choose_spec (patch_has_rep k ξ hp _)

theorem actualFlatDistance_metric (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (p q z : realLevelPatch (wts k) 0 ξ) :
    0 ≤ actualFlatDistance k ξ hp p q ∧
    (actualFlatDistance k ξ hp p q = 0 ↔ p = q) ∧
    actualFlatDistance k ξ hp p q = actualFlatDistance k ξ hp q p ∧
    actualFlatDistance k ξ hp p z ≤
      actualFlatDistance k ξ hp p q + actualFlatDistance k ξ hp q z := by
  let x := pick k ξ hp p
  let y := pick k ξ hp q
  let u := pick k ξ hp z
  change 0 ≤ sliceDistance k ξ hp x y ∧ (sliceDistance k ξ hp x y = 0 ↔ p = q) ∧
    sliceDistance k ξ hp x y = sliceDistance k ξ hp y x ∧ _
  obtain ⟨g,hg⟩ := (sliceDistance_isLeast k ξ hk hp x y).1
  refine ⟨hg ▸ dist_nonneg,?_,sliceDistance_symm k ξ hk hp x y,
    sliceDistance_triangle k ξ hk hp x y u⟩
  have hx : slicePointInPatch (wts k) 0 ξ x = p := Classical.choose_spec (patch_has_rep k ξ hp p)
  have hy : slicePointInPatch (wts k) 0 ξ y = q := Classical.choose_spec (patch_has_rep k ξ hp q)
  rw [sliceDistance_zero_iff k ξ hk hp,hx,hy]

theorem actualFlatDistance_cone (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : ActualSlice k ξ) (r s a b : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : coord k ξ x = (r : ℂ)*phase a) (hy : coord k ξ y = (s : ℂ)*phase b) :
    actualFlatDistance k ξ hp (slicePointInPatch (wts k) 0 ξ x)
      (slicePointInPatch (wts k) 0 ξ y) = coneDist k r s a b := by
  rw [actualFlatDistance_representatives k ξ hk hp,sliceDistance,
    (actual_slice_cone_least k ξ hk hp x y r s a b hr hs hx hy).csInf_eq]

#print axioms coord_injective
#print axioms exists_slice_coord
#print axioms residual_exponent_lattice
#print axioms slice_distances_eq_lattice
#print axioms actual_slice_cone_least
#print axioms angular_diameter
#print axioms sliceDistance_isLeast
#print axioms sliceDistance_triangle
#print axioms sliceDistance_zero_iff
#print axioms actualFlatDistance_representatives
#print axioms actualFlatDistance_metric
#print axioms actualFlatDistance_cone
end CannasHarness.Chapter24ActualTeardropFlatCone
