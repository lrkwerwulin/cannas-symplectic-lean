import CannasHarness.NativeUnitaryTangent
import Mathlib.Algebra.Module.TransferInstance

noncomputable section
open scoped InnerProductSpace Manifold ContDiff
namespace CannasHarness.NativeDelzant

/-- A separate carrier for the induced norm so ambient norm instances
do not reappear through a type synonym. -/
structure HermitianCarrier (E : Type*) where
  down : E

abbrev carrierDown {E : Type*} := @HermitianCarrier.down E

abbrev carrierEquiv (E : Type*) : HermitianCarrier E ≃ E :=
  ⟨HermitianCarrier.down, HermitianCarrier.mk, fun _ => rfl, fun _ => rfl⟩

instance {E : Type*} [AddCommGroup E] : AddCommGroup (HermitianCarrier E) :=
  (carrierEquiv E).addCommGroup

instance {A E : Type*} [Semiring A] [AddCommGroup E] [Module A E] :
    Module A (HermitianCarrier E) := (carrierEquiv E).module A

instance {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] :
    IsScalarTower ℝ ℂ (HermitianCarrier E) := (carrierEquiv E).isScalarTower ℝ ℂ

section Transport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℂ E] [FiniteDimensional ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Place the new Hermitian norm on a copy of the carrier, keeping the
original tangent norm available on E throughout. -/
@[implicit_reducible]
def liftedHermitianCore (Q : InnerProductSpace.Core ℂ E) :
    InnerProductSpace.Core ℂ (HermitianCarrier E) where
  inner u v := Q.inner (carrierDown u) (carrierDown v)
  conj_inner_symm u v := Q.conj_inner_symm (carrierDown u) (carrierDown v)
  re_inner_nonneg u := Q.re_inner_nonneg (carrierDown u)
  add_left u v w := Q.add_left (carrierDown u) (carrierDown v) (carrierDown w)
  smul_left u v z := Q.smul_left (carrierDown u) (carrierDown v) z
  definite u h := (carrierEquiv E).injective (Q.definite (carrierDown u) h)

@[implicit_reducible]
def liftedHermitianNorm (Q : InnerProductSpace.Core ℂ E) : NormedAddCommGroup (HermitianCarrier E) :=
  letI : InnerProductSpace.Core ℂ (HermitianCarrier E) := liftedHermitianCore Q
  (liftedHermitianCore Q).toNormedAddCommGroup

@[implicit_reducible]
def liftedHermitianSpace (Q : InnerProductSpace.Core ℂ E) :
    letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
    InnerProductSpace ℂ (HermitianCarrier E) := by
  letI : InnerProductSpace.Core ℂ (HermitianCarrier E) := liftedHermitianCore Q
  letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
  exact InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (HermitianCarrier E))

/-- The identity on underlying vectors, between the two actual topologies. -/
def liftedHermitianCompare (Q : InnerProductSpace.Core ℂ E) :
    letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
    letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
    letI : NormedSpace ℝ (HermitianCarrier E) := NormedSpace.restrictScalars ℝ ℂ (HermitianCarrier E)
    E ≃L[ℝ] HermitianCarrier E := by
  letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
  letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
  letI : NormedSpace ℝ (HermitianCarrier E) := NormedSpace.restrictScalars ℝ ℂ (HermitianCarrier E)
  letI : ContinuousSMul ℝ (HermitianCarrier E) := ⟨by
    have hc : Continuous (fun p : ℝ × HermitianCarrier E => (p.1 : ℂ) • p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
    convert hc using 1
    funext p
    have he : (p.1 : ℂ) = p.1 • (1 : ℂ) := by
      rw [Algebra.smul_def, mul_one, Complex.coe_algebraMap]
    rw [he, smul_assoc, one_smul]⟩
  exact (show HermitianCarrier E ≃ₗ[ℝ] E from (carrierEquiv E).linearEquiv ℝ).symm.toContinuousLinearEquiv

def liftedHermitianOperator (Q : InnerProductSpace.Core ℂ E) (T : E →ₗ[ℂ] E) :
    letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
    letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
    HermitianCarrier E →L[ℂ] HermitianCarrier E := by
  letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
  letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
  let e : HermitianCarrier E ≃ₗ[ℂ] E := (carrierEquiv E).linearEquiv ℂ
  letI : FiniteDimensional ℂ (HermitianCarrier E) := e.symm.finiteDimensional
  exact (e.symm.toLinearMap.comp (T.comp e.toLinearMap)).toContinuousLinearMap

theorem liftedHermitianOperator_continuous {X : Type*} [TopologicalSpace X]
    (Q : InnerProductSpace.Core ℂ E) (T : X → E →ₗ[ℂ] E)
    (ρ : X → E →L[ℝ] E) (hc : Continuous ρ)
    (h : ∀ x v, T x v = ρ x v) :
    letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
    letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
    Continuous (fun x => liftedHermitianOperator Q (T x)) := by
  letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
  letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
  letI : NormedSpace ℝ (HermitianCarrier E) := NormedSpace.restrictScalars ℝ ℂ (HermitianCarrier E)
  let e : HermitianCarrier E ≃ₗ[ℂ] E := (carrierEquiv E).linearEquiv ℂ
  letI : FiniteDimensional ℂ (HermitianCarrier E) := e.symm.finiteDimensional
  apply continuous_clm_apply.mpr
  intro v
  have he := (liftedHermitianCompare Q).continuous.comp (continuous_clm_apply.mp hc (carrierDown v))
  convert he using 1
  funext x
  change HermitianCarrier.mk (T x (carrierDown v)) = HermitianCarrier.mk (ρ x (carrierDown v))
  rw [h]
end Transport

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold (𝓘(ℝ, E)) ∞ M]
    [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- The continuous complex-linear action on the induced Hermitian tangent
norm uses exactly the original real derivative on vectors. -/
theorem torusFixedPointRepresentation_unitaryContinuous
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (w : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) w.form = w.form) :
    ∃ (K : E →ₗ[ℝ] E) (hK : ∀ u, K (K u) = -u),
      letI : Module ℂ E := polarComplexModule K hK
      ∃ (Q : InnerProductSpace.Core ℂ E)
        (R : Multiplicative (UnitTorus n) →* (E →ₗ[ℂ] E)),
        (∀ u v, Q.inner u v = ⟨Smooth.Form.eval₂ w.form x u (K v),
          Smooth.Form.eval₂ w.form x u v⟩) ∧
        (∀ t u, R t u = torusFixedPointRepresentation x hx h t u) ∧
        (∀ t u v, Q.inner (R t u) (R t v) = Q.inner u v) ∧
        letI : FiniteDimensional ℂ E := polarComplex_finite K hK
        letI : IsScalarTower ℝ ℂ E := polarComplex_scalarTower K hK
        letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
        letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
        Continuous (fun t : UnitTorus n => liftedHermitianOperator Q (R (Multiplicative.ofAdd t))) := by
  obtain ⟨K, hK, Q, R, hread, hR, hInv⟩ :=
    torusFixedPointRepresentation_unitaryCore x hx h w hw
  letI : Module ℂ E := polarComplexModule K hK
  letI : FiniteDimensional ℂ E := polarComplex_finite K hK
  letI : IsScalarTower ℝ ℂ E := polarComplex_scalarTower K hK
  exact ⟨K, hK, Q, R, hread, hR, hInv,
    liftedHermitianOperator_continuous Q (fun t => R (Multiplicative.ofAdd t))
      (fun t => torusFixedPointRepresentation x hx h (Multiplicative.ofAdd t))
      (torusFixedPointRepresentation_continuous x hx h)
      (fun t => hR (Multiplicative.ofAdd t))⟩
end Native
end CannasHarness.NativeDelzant
