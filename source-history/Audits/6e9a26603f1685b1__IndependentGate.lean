import CannasHarness.Chapter30ActualCouplingSplitCoordinateBasis
import CannasHarness.Chapter30ActualOriginalBookTorusCouplingEquivalence
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
noncomputable section
open Set Function Topology Manifold Module Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawActualTorusTopCoefficient
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "V" => EuclideanSpace ℝ (Fin 6)
local notation "J" => Fin 2
local notation "VY" => (J→ℝ)
local notation "BD" => CircleProductModel J
local notation "G" => (J→Circle)
local notation "TD" => (BD→L[ℝ]ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,VY)
local notation "K" => ActualNativeRegularLevelModel V VY
local notation "IKY" => ModelWithCorners.prod 𝓘(ℝ,K) IY
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- The actual rank-two original proper action on the actual native
six-dimensional ambient manifold, not a supplied coupling form
or basis. For fixed original level point the positive coefficient
is genuinely a degree-at-most-one polynomial in two variables.
This is not an already-integrated density claim. -/
theorem raw_actual_original_rank_two_positive_point_coefficient :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction BD G V M) (w : SymplecticForm V M) (μ : M→TD) (hμ : IsMomentMap ψ w μ),
      ψ.IsSymplectic w → IsProperMap μ →
    let f : M→VY := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    ∀ (a : VY) (ha : ∀ p : M,f p=a → Surjective (mfderiv IV IY f p)),
    let Z := ActualNativeRegularLevel f a
    let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hZ
    ∃ (c : ℝ) (_hc : 0<c)
      (d : Diffeomorph IKY IV (Z×actualNativeVectorDomainBall VY c)
        (actualNativeVectorMomentBand f hf.continuous a c) ∞)
      (b : Basis (PairIndex 3) ℝ (K×VY)),
      let B := actualNativeVectorDomainBall VY c
      let P : Form (K×VY) (Z×B) 2 := Form.pullback (fun p : Z×B => (d p:M)) w.form
      ∀ z : Z,∃ Q : MvPolynomial J ℝ,Q.totalDegree≤1 ∧
        ∀ t : B,Real.sqrt (LinearMap.BilinForm.toMatrix b (bookNativeCouplingTensorBilin (E:=K×VY) (P (z,t)))).det=
          MvPolynomial.eval (t:VY) Q := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  let f : M→VY := actualBookTorusDualCoordinates ∘ μ
  let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  let Z := ActualNativeRegularLevel f a
  let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace f hf a hZ
  letI := actualNativeRegularLevel_isManifold f hf a hZ
  obtain ⟨c,hc,d,α,hα,hND,hP,_,_,_⟩ :=
    actual_original_proper_book_torus_local_coupling_equivalence ψ w μ hμ hSymp hProper a ha
  let B := actualNativeVectorDomainBall VY c
  let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
  have hDim : Module.finrank ℝ (K×VY)=3*2 := by
    simp [ActualNativeRegularLevelModel,Module.finrank_prod]
  obtain ⟨b,h⟩ := book_actual_torus_model_positive_density_degrees hDim β α hα hc hND.2.2
  refine ⟨c,hc,d,b,?_⟩
  intro z
  obtain ⟨Q,hQ,hE⟩ := h z
  refine ⟨Q,by simpa using hQ,?_⟩
  intro t
  change Real.sqrt (LinearMap.BilinForm.toMatrix b
    (bookNativeCouplingTensorBilin (E:=K×VY) ((Form.pullback (fun p : Z×B => (d p:M)) w.form :
      Form (K×VY) (Z×B) 2) (z,t)))).det=_
  rw [hP]
  exact hE t

#print axioms raw_actual_original_rank_two_positive_point_coefficient
end CannasHarness.Smooth.Ch30BookCircle.RawActualTorusTopCoefficient
