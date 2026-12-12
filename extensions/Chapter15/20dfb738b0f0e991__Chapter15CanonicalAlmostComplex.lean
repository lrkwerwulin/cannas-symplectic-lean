import CannasHarness.Chapter15NativeComplexRealAtlas
import CannasHarness.CodexAIGCDolbeault

/-!
# Cannas Proposition15.2: the actual complex atlas determines canonical J

Print83–84/PDF91–92. The true complex chart derivative restricts to the
real derivative. Hence literal multiplication by i on the native tangent
coordinates gives a globally smooth almost complex structure, with the
actual chart-intertwining identity on every overlap and uniqueness.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch15CanonicalAlmostComplex
open Ch15NativeComplexRealAtlas
variable {C X : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
  [TopologicalSpace X] [ChartedSpace C X]
local notation "IC" => 𝓘(ℂ,C)
local notation "IR" => 𝓘(ℝ,C)

/-- Literal multiplication by i, bundled as an actual real continuous linear map. -/
def mulI : C →L[ℝ] C := (Complex.I • ContinuousLinearMap.id ℂ C).restrictScalars ℝ

@[simp] theorem mulI_apply (u : C) : mulI u = Complex.I • u := rfl

def endomorphism : TangentEndomorphism C X := fun _ => mulI (C := C)

variable [IsManifold 𝓘(ℂ,C) ∞ X] [IsManifold 𝓘(ℝ,C) ∞ X]

/-- Every actual inverse coordinate chart transports the original tangent
endomorphism to exactly the same constant native real-linear map i. -/
theorem endomorphism_inChart (p : X) {y : C} (hy : y ∈ (chartAt C p).target) :
    TangentEndomorphism.inChart (endomorphism (C := C) (X := X)) p y = mulI := by
  let e := chartAt C p
  let q := e.symm y
  let D : C →L[ℝ] C := mfderiv IR IR e q
  let S : C →L[ℝ] C := mfderiv IR IR e.symm y
  have hDS : D.comp S = ContinuousLinearMap.id ℝ C :=
    (mdifferentiable_chart (I := IR) p).comp_symm_deriv hy
  apply ContinuousLinearMap.ext
  intro u
  change D (mulI (S u)) = mulI u
  have hCom : D (mulI (S u)) = mulI (D (S u)) :=
    chart_mfderiv_commutes_I p q (e.map_target hy) (S u)
  exact hCom.trans (congrArg (mulI (C := C)) (congrArg (fun L : C →L[ℝ] C => L u) hDS))

/-- The actual canonical almost complex structure on the actual native
underlying real manifold, not a chosen atlas or an unproved smooth field. -/
def canonicalJ : AlmostComplexStructure C X where
  endomorphism := endomorphism
  square_neg p v := by
    change Complex.I • (Complex.I • (show C from v)) = -(show C from v)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  smooth p := by
    have h : ContDiffOn ℝ ∞ (fun _ : C => (mulI : C →L[ℝ] C)) (chartAt C p).target := contDiffOn_const
    exact h.congr (fun y hy => endomorphism_inChart p hy)

/-- Exact global well-definedness: every original chart intertwines the
actual constructed J with i, on every point of its original source. -/
theorem canonical_chart_compatible (p q : X) (hq : q ∈ (chartAt C p).source)
    (u : TangentSpace IR q) :
    let de : C →L[ℝ] C := mfderiv IR IR (chartAt C p) q
    de ((canonicalJ (C := C) (X := X)).endomorphism q u) = Complex.I • de u :=
  chart_mfderiv_commutes_I p q hq u

/-- The actual chart identities uniquely determine the actual original
endomorphism on every tangent fibre; the remaining structure fields are proofs. -/
theorem canonical_unique (J : AlmostComplexStructure C X)
    (hJ : ∀ p q : X, q ∈ (chartAt C p).source → ∀ u : TangentSpace IR q,
      let de : C →L[ℝ] C := mfderiv IR IR (chartAt C p) q
      de (J.endomorphism q u) = Complex.I • de u) : J = canonicalJ := by
  have hEnd : J.endomorphism = (canonicalJ (C := C) (X := X)).endomorphism := by
    funext q
    apply ContinuousLinearMap.ext
    intro u
    have h := hJ q q (mem_chart_source C q) u
    have hD : mfderiv IR IR (chartAt C q) q = ContinuousLinearMap.id ℝ C :=
      mfderiv_extChartAt_self (I := IR) (x := q)
    dsimp only at h
    rw [hD] at h
    exact h
  cases J
  cases hEnd
  rfl

/-- Canonical existence AND uniqueness, with the actual same-atlas
native derivative identities, for the genuine underlying real manifold. -/
theorem canonical_exists_unique :
    ∃! J : AlmostComplexStructure C X, ∀ p q : X, q ∈ (chartAt C p).source →
      ∀ u : TangentSpace IR q,
        let de : C →L[ℝ] C := mfderiv IR IR (chartAt C p) q
        de (J.endomorphism q u) = Complex.I • de u := by
  exact ⟨canonicalJ,canonical_chart_compatible,fun J hJ => canonical_unique J hJ⟩

end Ch15CanonicalAlmostComplex

namespace Ch15CanonicalAlmostComplex

/-- Exact unchanged original Proposition15.2 statement. The model and
both original smooth structures are precisely those of the archived type. -/
theorem proposition15_2 {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) X]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) ∞ X] [IsComplexManifold n X] :
    canonicalAlmostComplexStatement (n := n) (X := X) := canonical_exists_unique

/-- The underlying real smooth structure is itself DERIVED from the
actual original complex atlas. No extra real-smoothness premise is needed. -/
theorem canonical_from_complex_atlas {C X : Type*}
    [NormedAddCommGroup C] [NormedSpace ℂ C] [TopologicalSpace X] [ChartedSpace C X]
    [IsManifold 𝓘(ℂ,C) ∞ X] :
    letI : IsManifold 𝓘(ℝ,C) ∞ X := Ch15NativeComplexRealAtlas.realIsManifold
    ∃! J : AlmostComplexStructure C X, ∀ p q : X, q ∈ (chartAt C p).source →
      ∀ u : TangentSpace 𝓘(ℝ,C) q,
        let de : C →L[ℝ] C := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,C) (chartAt C p) q
        de (J.endomorphism q u) = Complex.I • de u := by
  letI : IsManifold 𝓘(ℝ,C) ∞ X := Ch15NativeComplexRealAtlas.realIsManifold
  exact canonical_exists_unique

#print axioms endomorphism_inChart
#print axioms canonical_unique
#print axioms proposition15_2
#print axioms canonical_from_complex_atlas
end Ch15CanonicalAlmostComplex
end CannasHarness.Smooth
