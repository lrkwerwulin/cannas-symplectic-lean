import CannasHarness.CodexAIGCUnnumbered05Billiards
import CannasHarness.CodexAIGCUnnumbered04MixedHessian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Cannas da Silva §5.2, printed pp. 30–32, frozen PDF pp. 38–40.
At an actual transverse planar chord the verified negative-length generating
function has a nonzero mixed Hessian. The strict velocity domain and the
specular reflection identity refer to the same geometric chord. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter
namespace CannasHarness.Smooth.Ch05Billiard

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Phase := CotangentModel ℝ

/-- The marked ordered endpoints are genuinely different points on the curve. -/
def chordDomain (χ : ℝ → Plane) : Set (ℝ × ℝ) :=
  {p | χ p.1 ≠ χ p.2}

theorem isOpen_chordDomain (χ : ℝ → Plane) (hχ : Continuous χ) :
    IsOpen (chordDomain χ) :=
  isOpen_ne_fun (hχ.comp continuous_fst) (hχ.comp continuous_snd)

def chord (χ : ℝ → Plane) (x y : ℝ) : Plane := χ y - χ x

def chordDet (d a : Plane) : ℝ := d 0 * a 1 - d 1 * a 0

def outgoingSpeed (χ : ℝ → Plane) (p : ℝ × ℝ) : ℝ :=
  ch05ChordComponent χ p.1 p.2 (deriv χ p.1)

def incomingSpeed (χ : ℝ → Plane) (p : ℝ × ℝ) : ℝ :=
  ch05ChordComponent χ p.1 p.2 (deriv χ p.2)

def negativeLength (χ : ℝ → Plane) (p : ℝ × ℝ) : ℝ :=
  ch05NegativeChord χ p.1 p.2

theorem det_product_eq_gram (d a b : Plane) :
    chordDet d a * chordDet d b =
      ⟪a,b⟫_ℝ * ⟪d,d⟫_ℝ - ⟪d,a⟫_ℝ * ⟪d,b⟫_ℝ := by
  simp only [chordDet, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Pi.star_apply, star_trivial]
  ring

/-- Quotient rule for the genuine outgoing speed: the two endpoint
transversality determinants give the exact scalar mixed derivative. -/
theorem outgoingSpeed_hasDerivAt_right
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (x y : ℝ) (hxy : χ x ≠ χ y) :
    HasDerivAt (fun s ↦ outgoingSpeed χ (x,s))
      (chordDet (chord χ x y) (deriv χ x) *
        chordDet (chord χ x y) (deriv χ y) / ‖chord χ x y‖ ^ 3) y := by
  let a := deriv χ x
  let b := deriv χ y
  let d := chord χ x y
  let L := ‖χ x - χ y‖
  have hy : HasDerivAt χ b y := (hχ.differentiable (by simp) y).hasDerivAt
  have hnum : HasDerivAt (fun s ↦ ⟪chord χ x s,a⟫_ℝ) ⟪a,b⟫_ℝ y := by
    let K : Plane →L[ℝ] ℝ := innerSL ℝ a
    have hD := (K.hasFDerivAt.comp_hasDerivAt y (hy.sub_const (χ x)))
    have he : (fun s ↦ K (χ s - χ x)) = fun s ↦ ⟪chord χ x s,a⟫_ℝ := by
      funext s
      change ⟪a,χ s - χ x⟫_ℝ = ⟪χ s - χ x,a⟫_ℝ
      exact real_inner_comm (χ s - χ x) a
    change HasDerivAt (fun s ↦ K (χ s - χ x)) (K b) y at hD
    rw [he] at hD
    exact hD
  have hlen : HasDerivAt (fun s ↦ ‖χ x - χ s‖)
      (ch05ChordComponent χ x y b) y := by
    have h := (ch05NegativeChord_hasDerivAt_right χ x y b hy hxy).neg
    have he : (-(fun t ↦ ch05NegativeChord χ x t)) = fun t ↦ ‖χ x - χ t‖ := by
      funext t
      change -(-‖χ x - χ t‖) = ‖χ x - χ t‖
      exact neg_neg _
    rw [he, neg_neg] at h
    exact h
  have hL : L ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hcL : ‖d‖ = L := norm_sub_rev _ _
  have hLsq : L ^ 2 = ⟪d,d⟫_ℝ := by rw [← hcL, real_inner_self_eq_norm_sq]
  have h : HasDerivAt (fun s ↦ outgoingSpeed χ (x,s))
      ((⟪a,b⟫_ℝ * L - ⟪d,a⟫_ℝ * (⟪d,b⟫_ℝ / L)) / L ^ 2) y :=
    hnum.div hlen hL
  convert h using 1
  rw [show chord χ x y = d from rfl, hcL, det_product_eq_gram, ← hLsq]
  field_simp [hL]
  ring

/-- At a noncollision point the covector in the true left generating
projection evaluates to the old signed outgoing-speed formula. -/
theorem generatingCoordinateLeft_apply_one
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (x y : ℝ) (hxy : χ x ≠ χ y) :
    generatingCoordinateLeft (negativeLength χ) (x,y) 1 = outgoingSpeed χ (x,y) := by
  have hp : (x,y) ∈ chordDomain χ := hxy
  have hf : ContDiffAt ℝ ∞ (negativeLength χ) (x,y) :=
    ((ch05NegativeChord_smoothOn χ hχ) _ hp).contDiffAt
      ((isOpen_chordDomain χ hχ.continuous).mem_nhds hp)
  let j : ℝ → ℝ × ℝ := fun t ↦ (t,y)
  have hj : HasDerivAt j ((1,0) : ℝ × ℝ) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hj
  have hd := ch05NegativeChord_hasDerivAt_left χ x y (deriv χ x)
    (hχ.differentiable (by simp) x).hasDerivAt hxy
  exact h.unique hd

/-- The right graph projection uses the negative of the actual right
partial derivative, so its covector evaluates to the incoming speed. -/
theorem generatingCoordinateRight_neg_apply_one
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (x y : ℝ) (hxy : χ x ≠ χ y) :
    (-generatingCoordinateRight (negativeLength χ) (x,y)) 1 = incomingSpeed χ (x,y) := by
  have hp : (x,y) ∈ chordDomain χ := hxy
  have hf : ContDiffAt ℝ ∞ (negativeLength χ) (x,y) :=
    ((ch05NegativeChord_smoothOn χ hχ) _ hp).contDiffAt
      ((isOpen_chordDomain χ hχ.continuous).mem_nhds hp)
  let j : ℝ → ℝ × ℝ := fun t ↦ (x,t)
  have hj : HasDerivAt j ((0,1) : ℝ × ℝ) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hj
  have hd := ch05NegativeChord_hasDerivAt_right χ x y (deriv χ y)
    (hχ.differentiable (by simp) y).hasDerivAt hxy
  have hEq : generatingCoordinateRight (negativeLength χ) (x,y) 1 = -incomingSpeed χ (x,y) :=
    h.unique hd
  rw [neg_apply, hEq, neg_neg]

private theorem generatingCoordinateLeft_contDiffAt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (generatingCoordinateLeft f) p := by
  let L := (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
  exact L.contDiff.contDiffAt.comp p (hf.fderiv_right (by simp))

/-- Source-domain mixed Hessian, evaluated on the unit vectors in both
one-dimensional base factors, is the actual derivative of v. -/
theorem mixedHessian_apply_one_one
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (x y : ℝ) (hxy : χ x ≠ χ y) :
    generatingMixedHessian (negativeLength χ) (x,y) 1 1 =
      chordDet (chord χ x y) (deriv χ x) *
        chordDet (chord χ x y) (deriv χ y) / ‖chord χ x y‖ ^ 3 := by
  let f := negativeLength χ
  let g := fun s : ℝ ↦ generatingCoordinateLeft f (x,s)
  let j : ℝ → ℝ × ℝ := fun s ↦ (x,s)
  let e := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hh : (x,y) ∈ chordDomain χ := hxy
  have hf : ContDiffAt ℝ ∞ f (x,y) :=
    ((ch05NegativeChord_smoothOn χ hχ) _ hh).contDiffAt
      ((isOpen_chordDomain χ hχ.continuous).mem_nhds hh)
  have hj : ContDiffAt ℝ ∞ j y := contDiffAt_const.prodMk contDiffAt_id
  have hg : DifferentiableAt ℝ g y :=
    ((generatingCoordinateLeft_contDiffAt f (x,y) hf).comp y hj).differentiableAt (by simp)
  have hd := (e.hasFDerivAt.comp_hasDerivAt y hg.hasDerivAt)
  have he : (fun s ↦ e (g s)) =ᶠ[𝓝 y] (fun s ↦ outgoingSpeed χ (x,s)) := by
    have hnear : ∀ᶠ s in 𝓝 y, j s ∈ chordDomain χ :=
      hj.continuousAt.eventually_mem ((isOpen_chordDomain χ hχ.continuous).mem_nhds hh)
    filter_upwards [hnear] with s hs
    exact generatingCoordinateLeft_apply_one χ hχ x s hs
  have h₁ : HasDerivAt (fun s ↦ e (g s))
      (generatingMixedHessian f (x,y) 1 1) y := hd
  exact (h₁.congr_of_eventuallyEq he.symm).unique (outgoingSpeed_hasDerivAt_right χ hχ x y hxy)

/-- A real continuous covector is specified by its value at one. -/
theorem realCovector_apply (v : ℝ →L[ℝ] ℝ) (x : ℝ) : v x = x * v 1 := by
  have h := v.map_smul x (1 : ℝ)
  simpa [smul_eq_mul] using h

theorem mixedHessian_real_equiv_of_transverse
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (x y : ℝ) (hxy : χ x ≠ χ y)
    (hx : chordDet (chord χ x y) (deriv χ x) ≠ 0)
    (hy : chordDet (chord χ x y) (deriv χ y) ≠ 0) :
    ∃ e : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ),
      (e : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) = generatingMixedHessian (negativeLength χ) (x,y) := by
  let B := generatingMixedHessian (negativeLength χ) (x,y)
  let k := B 1 1
  have hk : k ≠ 0 := by
    change generatingMixedHessian (negativeLength χ) (x,y) 1 1 ≠ 0
    rw [mixedHessian_apply_one_one χ hχ x y hxy]
    exact div_ne_zero (mul_ne_zero hx hy) (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr hxy.symm)))
  have hB (r s : ℝ) : B r s = s * (r * k) := by
    rw [realCovector_apply (B r) s]
    have hr : B r = r • B 1 := by simpa [smul_eq_mul] using B.map_smul r (1 : ℝ)
    rw [hr]
    rfl
  have hi : Function.Injective B := by
    intro r s h
    have H := DFunLike.congr_fun h (1 : ℝ)
    rw [hB,hB,one_mul,one_mul] at H
    exact mul_right_cancel₀ hk H
  have hs : Function.Surjective B := by
    intro v
    refine ⟨v 1 / k, ?_⟩
    apply ContinuousLinearMap.ext
    intro s
    rw [hB,realCovector_apply v s,div_mul_cancel₀ _ hk]
  let e := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end CannasHarness.Smooth.Ch05Billiard
