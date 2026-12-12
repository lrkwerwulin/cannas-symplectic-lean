import CannasHarness.Chapter28ActualOriginalCechHamiltonianCorrection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualOriginalCechHamiltonianCorrection
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhases
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhysicalCorner
open CannasHarness.Chapter28ActualCrossMarkedNativeCechNormalized
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Chapter28ActualOriginalCechHamiltonianCorrection

local notation "I₀" => Fin 1
local notation "I₁" => Fin 2
local notation "I₂" => Fin 3
local notation "J₀" => Fin 2
local notation "J₁" => Fin 1
local notation "J₂" => Fin 0
local notation "N" => Fin 3
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local notation "D₀" => CircleProductModel J₀
local notation "L₀" => (J₀→Circle)
local notation "F₀" => (J₀→ℝ)
local notation "W₀" => (I₀→Complex)
local notation "X₀" => ActualGaugeStockSpace I₀ J₀
local instance angleAtlas₀ : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace J₀
local instance stockAtlas₀ : ChartedSpace (D₀×(F₀×W₀)) X₀ := prodChartedSpace D₀ L₀ (F₀×W₀) (F₀×W₀)
local notation "D₁" => CircleProductModel J₁
local notation "L₁" => (J₁→Circle)
local notation "F₁" => (J₁→ℝ)
local notation "W₁" => (I₁→Complex)
local notation "X₁" => ActualGaugeStockSpace I₁ J₁
local instance angleAtlas₁ : ChartedSpace D₁ L₁ := standardCircleProductChartedSpace J₁
local instance stockAtlas₁ : ChartedSpace (D₁×(F₁×W₁)) X₁ := prodChartedSpace D₁ L₁ (F₁×W₁) (F₁×W₁)
local notation "D₂" => CircleProductModel J₂
local notation "L₂" => (J₂→Circle)
local notation "F₂" => (J₂→ℝ)
local notation "W₂" => (I₂→Complex)
local notation "X₂" => ActualGaugeStockSpace I₂ J₂
local instance angleAtlas₂ : ChartedSpace D₂ L₂ := standardCircleProductChartedSpace J₂
local instance stockAtlas₂ : ChartedSpace (D₂×(F₂×W₂)) X₂ := prodChartedSpace D₂ L₂ (F₂×W₂) (F₂×W₂)

variable {E F M P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- No corrective scalar, center phase, common corner or
symplectomorphism is a supplied input. On the true original
source/target overlap of three differently marked rank-three
arrows the new correction is literally df in period coordinates. -/
theorem raw_actualOriginalLocalHamiltonianCorrection_from_witness
    (a:G→M→M) (Ω:Form E M 2) (μ:M→V)
    (φ:SmoothAction Dɢ G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (S:ActualNativeComparisonAtlas (Fin 3) a φ.action μ ν Ω ζ.form)
    (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ φ ν)
    (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ φ ν)
    (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ φ ν)
    (hR₀:∀i:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice i)=A₀.realBasis i)
    (hR₁:∀i:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice i)=A₁.realBasis i)
    (hR₂:∀i:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice i)=A₂.realBasis i)
    (x:P) (hx:x∈actualMarkedNativeCechWalkDomain A₀.affine.nativeChart A₁.affine.nativeChart A₂.affine.nativeChart
      (S.transition 0 1) (S.transition 1 2) (S.transition 0 2)) :
    let U := actualMarkedNativeCechWalkDomain A₀.affine.nativeChart A₁.affine.nativeChart A₂.affine.nativeChart
      (S.transition 0 1) (S.transition 1 2) (S.transition 0 2)
    ∃(Q O:Set V) (f:V→ℝ) (C:G) (B:PartialDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) P P ∞),
      let U' := U∩ν ⁻¹' O
      let Z := (S.arrows 0).source∩(S.arrows 0) ⁻¹' U'
      IsOpen U' ∧ x∈U' ∧ B.source=U' ∧ B.target=U' ∧
      (∀y∈U', B y=φ.action (C*actualStockPeriodExp (actualPhysicalGaugeAngle Q f (ν y))) y) ∧
      (∀y∈U', ν (B y)=ν y ∧ Form.pullback (B:P→P) ζ.form y=ζ.form y) ∧
      (∀g:G,∀y∈U',φ.action g y∈U' ∧ B (φ.action g y)=φ.action g (B y)) ∧
      f (ν x)=0 ∧ actualPhysicalGaugeAngle Q f (ν x)=0 ∧ B x=φ.action C x ∧
      EqOn B (S.transition 0 1) U' ∧ (∃z∈Z,(S.arrows 0) z=x) ∧
      EqOn (B∘S.arrows 0) (S.arrows 1) Z := by
  intro U
  obtain ⟨_,_,_,_,p₁,p₂,Q,O,B,_,_,_,_,_,_,hU,hxU,_,hB,_,hComp,hf,hAngle,hC,_,_,hz,hEq⟩ :=
    exists_actualOriginalCechHamiltonianCorrection φ ζ ν A₀ A₁ A₂ S 0 1 2 hφ hν hR₀ hR₁ hR₂ x hx
  refine ⟨Q,O,(fun v↦p₂.physicalScalar v-p₁.physicalScalar v),p₂.anchorPhase A₂.lattice/p₁.anchorPhase A₁.lattice,
    B,hU,hxU,hB.source_eq,hB.target_eq,?_,fun y hy↦⟨hB.moment y hy,hB.symplectic y hy⟩,
    hB.equivariant,hf,hAngle,hC,hComp,hz,hEq⟩
  intro y _
  exact congrFun hB.forward y

set_option backward.isDefEq.respectTransparency true in
/-- Independent coefficient check: an affine physical potential
recovers its actual period-one vector on every point of a real
convex Q, with no assumption that the evaluation point is interior. -/
theorem raw_actualPhysicalAffineGauge_has_calibrated_angle
    (a:N→ℝ) (Q:Set V) (hQ:Convex ℝ Q) (hi:(interior Q).Nonempty) (v:V) (hv:v∈Q) :
    actualPhysicalGaugeAngle Q (actualOriginalPhysicalAngleCovector a) v=a :=
  actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q (actualOriginalPhysicalAngleCovector a) v a
    (uniqueDiffOn_convex hQ hi v hv)
    (ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=V) (F:=ℝ)
      (actualOriginalPhysicalAngleCovector a)).hasFDerivWithinAt

#print axioms raw_actualOriginalLocalHamiltonianCorrection_from_witness
#print axioms raw_actualPhysicalAffineGauge_has_calibrated_angle
end RawActualOriginalCechHamiltonianCorrection
