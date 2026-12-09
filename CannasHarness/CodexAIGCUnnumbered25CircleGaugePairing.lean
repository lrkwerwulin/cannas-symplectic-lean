import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! §25.5, physical pp.167–169: real-normalized circle gauge infinitesimal
shift and the signed curvature pairing. Integration and the relevant
Stokes/Leibniz statements are explicit surface inputs, not asserted here. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Differential of a smooth real function encoded as an actual one-form. -/
def ch25Differential (X : M → ℝ) : Form E M 1 :=
  fun p => ContinuousAlternatingMap.ofSubsingleton ℝ
    (TangentSpace 𝓘(ℝ,E) p) ℝ 0 (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) X p)

/-- The infinitesimal circle gauge action on the affine connection space,
in real coordinates on the circle Lie algebra. -/
def ch25CircleGaugeGenerator (X : M → ℝ) : Form E M 1 :=
  -ch25Differential X

/-- Ordinary wedge of two actual one-forms, with no extra factor. -/
def ch25WedgeOne (α β : Form E M 1) : Form E M 2 := fun p =>
  let a : E [⋀^Fin 1]→L[ℝ] ℝ := α p
  let b : E [⋀^Fin 1]→L[ℝ] ℝ := β p
  let f : E →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm a
  let out : E [⋀^Fin 2]→L[ℝ] ℝ := ContinuousAlternatingMap.alternatizeUncurryFin (f.smulRight b)
  out

theorem ch25WedgeOne_eval (α β : Form E M 1) (p : M) (u v : E) :
    Form.eval₂ (ch25WedgeOne α β) p u v =
      Form.eval₁ α p u * Form.eval₁ β p v - Form.eval₁ α p v * Form.eval₁ β p u := by
  let a : E [⋀^Fin 1]→L[ℝ] ℝ := α p
  let b : E [⋀^Fin 1]→L[ℝ] ℝ := β p
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  let f := e.symm a
  have hf (z : E) : f z = a ![z] := by
    have he := congrArg (fun c : E [⋀^Fin 1]→L[ℝ] ℝ => c ![z]) (e.apply_symm_apply a)
    exact he
  change ContinuousAlternatingMap.alternatizeUncurryFin (f.smulRight b) ![u,v] =
    a ![u] * b ![v] - a ![v] * b ![u]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hv : Fin.removeNth 0 (![u,v] : Fin 2 → E) = ![v] := by
    funext i
    fin_cases i <;> rfl
  have hu : Fin.removeNth 1 (![u,v] : Fin 2 → E) = ![u] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, hu]
  simp [ContinuousLinearMap.smulRight_apply, hf, sub_eq_add_neg]


/-- Pairing of the real-normalized curvature with a smooth test function
via integration of a scalar multiple of an actual top-degree form. -/
def ch25CurvaturePairing (integral : Form E M 2 →ₗ[ℝ] ℝ)
    (F : Form E M 2) (X : M → ℝ) : ℝ :=
  integral (fun p => X p • F p)

/-- The form giving the standard weak symplectic pairing of variations.
No assertion of an isomorphism to a continuous or algebraic dual is made. -/
def ch25VariationPairing (integral : Form E M 2 →ₗ[ℝ] ℝ)
    (α β : Form E M 1) : ℝ :=
  integral (ch25WedgeOne α β)

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- Precisely the surface integration inputs used by the calculation:
Stokes for the smooth product one-form Xa, and the degree-(0,1)
Leibniz identity. The integration functional is supplied, not constructed. -/
structure Ch25SurfaceInputs (integral : Form E M 2 →ₗ[ℝ] ℝ) where
  dimension_two : Module.finrank ℝ E = 2
  stokes_product : ∀ (X : M → ℝ) (a : Form E M 1),
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ X → Form.IsSmooth a →
    integral (Form.exteriorDerivative (fun p => X p • a p)) = 0
  leibniz_product : ∀ (X : M → ℝ) (a : Form E M 1),
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ X → Form.IsSmooth a →
    Form.exteriorDerivative (fun p => X p • a p) =
      ch25WedgeOne (ch25Differential X) a + fun p => X p • Form.exteriorDerivative a p

theorem ch25WedgeOne_neg_left (α β : Form E M 1) :
    ch25WedgeOne (-α) β = -ch25WedgeOne α β := by
  funext p
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := 1)
  let a : E [⋀^Fin 1]→L[ℝ] ℝ := α p
  let b : E [⋀^Fin 1]→L[ℝ] ℝ := β p
  change A ((e.symm (-a)).smulRight b) = -(A ((e.symm a).smulRight b))
  rw [map_neg, ← map_neg A]
  apply congrArg A
  ext1 x
  change -(e.symm a x) • b = -((e.symm a x) • b)
  exact neg_smul (e.symm a x) b

/-- The §25.5 Hamiltonian pairing, with the actual infinitesimal shift −dX
and actual curvature variation dα. This is exactly integration by parts;
it does not assert the existence of an infinite-dimensional symplectic manifold. -/
theorem ch25CircleGauge_curvaturePairing
    {integral : Form E M 2 →ₗ[ℝ] ℝ} (S : Ch25SurfaceInputs integral)
    (X : M → ℝ) (a : Form E M 1)
    (hX : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ X) (ha : Form.IsSmooth a) :
    ch25CurvaturePairing integral (Form.exteriorDerivative a) X =
      ch25VariationPairing integral (ch25CircleGaugeGenerator X) a := by
  have h := S.stokes_product X a hX ha
  rw [S.leibniz_product X a hX ha, map_add] at h
  unfold ch25CurvaturePairing ch25VariationPairing ch25CircleGaugeGenerator
  rw [ch25WedgeOne_neg_left, map_neg]
  exact eq_neg_of_add_eq_zero_right h


/-- The product-chart differential is linear along smooth affine variation
lines, for the exact existing exterior derivative on manifold forms. -/
theorem ch25ExteriorDerivative_add_smul (A a : Form E M 1)
    (hA : Form.IsSmooth A) (ha : Form.IsSmooth a) (t : ℝ) :
    Form.exteriorDerivative (A + t • a) =
      Form.exteriorDerivative A + t • Form.exteriorDerivative a := by
  funext p
  let U := (chartAt E p).target
  let x := chartAt E p p
  have hx : x ∈ U := (chartAt E p).map_source (mem_chart_source E p)
  have hU : UniqueDiffWithinAt ℝ U x := (chartAt E p).open_target.uniqueDiffOn x hx
  have he : Form.inChart (A + t • a) p =
      Form.inChart A p + t • Form.inChart a p := by
    funext y
    let e := (chartAt E p).symm
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e y
    let f : E [⋀^Fin 1]→L[ℝ] ℝ := A (e y)
    let g : E [⋀^Fin 1]→L[ℝ] ℝ := a (e y)
    let C : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.compContinuousLinearMapCLM D
    change C (f + t • g) = C f + t • C g
    rw [map_add, map_smul]
  have hd₁ : DifferentiableWithinAt ℝ (Form.inChart A p) U x := (hA p x hx).differentiableWithinAt (by simp)
  have hd₂ : DifferentiableWithinAt ℝ (t • Form.inChart a p) U x := ((ha p).const_smul t x hx).differentiableWithinAt (by simp)
  have hd : extDerivWithin (Form.inChart (A+t • a) p) U x =
      extDerivWithin (Form.inChart A p) U x + t • extDerivWithin (Form.inChart a p) U x := by
    rw [he, extDerivWithin_add hU hd₁ hd₂, extDerivWithin_smul _ _ hU]
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p
  let C : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM D
  have hc := congrArg C hd
  change C (extDerivWithin (Form.inChart (A+t • a) p) U x) =
    C (extDerivWithin (Form.inChart A p) U x) + t • C (extDerivWithin (Form.inChart a p) U x)
  exact hc.trans (by rw [map_add, map_smul])

/-- Curvature of the circle connection in affine coordinates based at A₀:
the fixed base curvature is amended by the exterior derivative on the base. -/
def ch25AffineCurvature (F₀ : Form E M 2) (A : Form E M 1) : Form E M 2 :=
  F₀ + Form.exteriorDerivative A

/-- Along the actual affine circle-connection line A+t·a, the moment
component has directional derivative Ω(−dX,a). -/
theorem ch25CircleGauge_affineMoment_hasDerivAt
    {integral : Form E M 2 →ₗ[ℝ] ℝ} (S : Ch25SurfaceInputs integral)
    (F₀ : Form E M 2) (A a : Form E M 1) (X : M → ℝ) (t : ℝ)
    (hA : Form.IsSmooth A) (ha : Form.IsSmooth a)
    (hX : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ X) :
    HasDerivAt (fun s => ch25CurvaturePairing integral (ch25AffineCurvature F₀ (A+s • a)) X)
      (ch25VariationPairing integral (ch25CircleGaugeGenerator X) a) t := by
  let b := ch25CurvaturePairing integral (ch25AffineCurvature F₀ A) X
  let c := ch25CurvaturePairing integral (Form.exteriorDerivative a) X
  have he : (fun s => ch25CurvaturePairing integral (ch25AffineCurvature F₀ (A+s • a)) X) =
      fun s => b + s*c := by
    funext s
    unfold ch25CurvaturePairing ch25AffineCurvature b c
    rw [ch25ExteriorDerivative_add_smul A a hA ha, ← add_assoc]
    have hl : (fun p => X p • ((F₀ + Form.exteriorDerivative A) + s • Form.exteriorDerivative a) p) =
        (fun p => X p • (F₀ + Form.exteriorDerivative A) p) +
          s • (fun p => X p • Form.exteriorDerivative a p) := by
      funext p
      let u : E [⋀^Fin 2]→L[ℝ] ℝ := (F₀ + Form.exteriorDerivative A) p
      let v : E [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative a p
      change X p • (u + s • v) = X p • u + s • (X p • v)
      rw [smul_add, smul_comm (X p) s v]
    rw [hl, map_add, map_smul]
    rfl
  have hc : c = ch25VariationPairing integral (ch25CircleGaugeGenerator X) a :=
    ch25CircleGauge_curvaturePairing S X a hX ha
  rw [he, ← hc]
  simpa using (((hasDerivAt_id t).mul_const c).const_add b)

#print axioms ch25WedgeOne_eval
#print axioms ch25WedgeOne_neg_left
#print axioms ch25CircleGauge_curvaturePairing
#print axioms ch25ExteriorDerivative_add_smul
#print axioms ch25CircleGauge_affineMoment_hasDerivAt

end CannasHarness.Smooth
