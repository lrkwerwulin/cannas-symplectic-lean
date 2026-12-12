import CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeHamiltonianGaugeVariation
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph

variable {N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "Iᵛ" => 𝓘(ℝ,V)
local notation "Iᵃ" => 𝓘(ℝ,Vᵃ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The within physical derivation becomes an ordinary native
derivative on the original open set mapping into the corner.
No extension across the physical boundary is imposed. -/
theorem actualNativePhysicalGaugeAngle_comp_hasMFDerivAt
    (μ:M→V) (Q:Set V) (f:V→ℝ) (U:Set M) (hU:IsOpen U)
    (hμ:ContMDiff Iₘ Iᵛ ∞ μ) (hUQ:MapsTo μ U Q)
    (hUn:UniqueDiffOn ℝ Q) (hf:ContDiffOn ℝ ∞ f Q) (x:M) (hx:x∈U) :
    HasMFDerivAt Iₘ Iᵃ (actualPhysicalGaugeAngle Q f∘μ) x
      ((actualPhysicalGaugeAngleDifferential Q f (μ x)).comp
        (mfderiv Iₘ Iᵛ μ x:E→L[ℝ]V)) := by
  have hDμ := (hμ.mdifferentiableAt (x:=x) (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s:=U)
  have hA := (actualPhysicalGaugeAngle_hasFDerivWithinAt Q f hUn hf (μ x) (hUQ hx)).hasMFDerivWithinAt
  exact (hA.comp x hDμ hUQ).hasMFDerivAt (hU.mem_nhds hx)

/-- Full original symplectic form preservation, also at points
whose physical moment lies on a genuine singular face. The actual
moving-phase terms cancel by the true within Hessian symmetry. -/
theorem actualNativePhysicalGaugeMap_preservesForm
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (Q:Set V) (hQ:Convex ℝ Q) (hi:(interior Q).Nonempty) (f:V→ℝ) (hf:ContDiffOn ℝ ∞ f Q)
    (C:G) (U:Set M) (hU:IsOpen U) (hUQ:MapsTo μ U Q) (x:M) (hx:x∈U) :
    Form.pullback (actualNativePhysicalGaugeMap ψ μ Q f C) η.form x=η.form x := by
  let b := actualNativePhysicalGaugeMap ψ μ Q f C
  let a := actualPhysicalGaugeAngle Q f∘μ
  let dμ : E→L[ℝ]V := mfderiv Iₘ Iᵛ μ x
  let A := (actualPhysicalGaugeAngleDifferential Q f (μ x)).comp dμ
  have ha : HasMFDerivAt Iₘ Iᵃ a x A :=
    actualNativePhysicalGaugeAngle_comp_hasMFDerivAt μ Q f U hU hμ.smooth hUQ (uniqueDiffOn_convex hQ hi) hf x hx
  have hb : b=ᶠ[𝓝 x](fun y↦ψ.action (C*actualStockPeriodExp (a y)) y) :=
    Filter.Eventually.of_forall (fun _↦rfl)
  have hs (v w:E) : Form.eval₂ (Form.pullback b η.form) x v w=Form.eval₂ η.form x v w := by
    have he := actualNativeHamiltonianGauge_pullbackEval ψ η μ hψ hμ b a C x A ha hb v w
    have hSym : dμ w (actualStockPeriodExponentialJet (A v))=dμ v (actualStockPeriodExponentialJet (A w)) :=
      actualPhysicalGaugeAngleDifferential_pair_symm Q f hQ hi hf (μ x) (hUQ hx) (dμ v) (dμ w)
    change Form.eval₂ (Form.pullback b η.form) x v w=
      Form.eval₂ η.form x v w+dμ w (actualStockPeriodExponentialJet (A v))-dμ v (actualStockPeriodExponentialJet (A w)) at he
    rwa [hSym,add_sub_cancel_right] at he
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z=![z 0,z 1] := by funext t; fin_cases t <;> rfl
  rw [hz]
  exact hs (z 0) (z 1)

/-- The physical gauge's actual period-one infinitesimal field
has the native Hamiltonian equation for the ordinary original
function f∘μ on the given open part. Its sign is the one in
the original moment-map definition. -/
theorem actualNativePhysicalGauge_hamiltonianEquation
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (Q:Set V) (f:V→ℝ) (hf:ContDiffOn ℝ ∞ f Q)
    (U:Set M) (hU:IsOpen U) (hUQ:MapsTo μ U Q) (x:M) (hx:x∈U) (v:E) :
    (mfderiv Iₘ 𝓘(ℝ,ℝ) (f∘μ) x:E→L[ℝ]ℝ) v=
      Form.eval₂ η.form x
        (ψ.fundamental (actualStockPeriodExponentialJet (actualPhysicalGaugeAngle Q f (μ x))) x) v := by
  let dμ : E→L[ℝ]V := mfderiv Iₘ Iᵛ μ x
  let L := fderivWithin ℝ f Q (μ x)
  have hfD : HasFDerivWithinAt f L Q (μ x) :=
    (hf.differentiableOn (by simp) (μ x) (hUQ hx)).hasFDerivWithinAt
  have hDμ := (hμ.smooth.mdifferentiableAt (x:=x) (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s:=U)
  have h := ((hfD.hasMFDerivWithinAt).comp x hDμ hUQ).hasMFDerivAt (hU.mem_nhds hx)
  have hJ : (mfderiv Iₘ 𝓘(ℝ,ℝ) (f∘μ) x:E→L[ℝ]ℝ) v=L (dμ v) :=
    congrArg (fun j:E→L[ℝ]ℝ↦j v) h.mfderiv
  have hPair := actualNativeGaugeMomentDerivative_pair ψ η μ hμ x v
    (actualStockPeriodExponentialJet (actualPhysicalGaugeAngle Q f (μ x)))
  exact hJ.trans ((actualPhysicalGaugeAngle_covector Q f (μ x) (dμ v)).symm.trans hPair)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Output of the true physical correction construction.
The set U is the literal original domain and target. The
phase constant is retained in the exact map, not set to one. -/
structure ActualNativePhysicalSymplecticGauge
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (μ:M→V)
    (Q:Set V) (f:V→ℝ) (C:G) (U:Set M) (b:T) : Prop where
  source_eq : b.source=U
  target_eq : b.target=U
  forward : (b:M→M)=actualNativePhysicalGaugeMap ψ μ Q f C
  moment : ∀x∈U,μ (b x)=μ x
  equivariant : ∀g:G,∀x∈U,ψ.action g x∈U ∧ b (ψ.action g x)=ψ.action g (b x)
  symplectic : ∀x∈U,Form.pullback (b:M→M) η.form x=η.form x

/-- Construct the actual original native local symplectomorphism
from the physical within scalar differential and an actual
constant phase. The full original symplectic form, not only its
restriction to an axis or orbit, is preserved on the source. -/
theorem exists_actualNativePhysicalSymplecticGauge
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (Q:Set V) (hQ:Convex ℝ Q) (hi:(interior Q).Nonempty) (f:V→ℝ) (hf:ContDiffOn ℝ ∞ f Q) (C:G)
    (U:Set M) (hU:IsOpen U) (hG:∀g:G,∀x∈U,ψ.action g x∈U) (hUQ:MapsTo μ U Q) :
    ∃b:T,ActualNativePhysicalSymplecticGauge ψ η μ Q f C U b := by
  have hInv := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
  let b := actualNativePhysicalGaugeDiffeomorph ψ μ Q f C U hU hG hμ.smooth hInv hUQ (uniqueDiffOn_convex hQ hi) hf
  obtain ⟨hs,ht,hb⟩ := actualNativePhysicalGaugeDiffeomorph_map ψ μ Q f C U hU hG hμ.smooth hInv hUQ
    (uniqueDiffOn_convex hQ hi) hf
  refine ⟨b,hs,ht,hb,?_,?_,?_⟩
  · intro x _
    exact actualNativeMomentDrivenPeriodShift_moment ψ μ (actualPhysicalGaugeAngle Q f) C hInv x
  · intro g x hx
    exact ⟨hG g x hx,actualNativeMomentDrivenPeriodShift_equivariant ψ μ (actualPhysicalGaugeAngle Q f) C hInv g x⟩
  · intro x hx
    exact actualNativePhysicalGaugeMap_preservesForm ψ η μ hψ hμ Q hQ hi f hf C U hU hUQ x hx

#print axioms actualNativePhysicalGaugeAngle_comp_hasMFDerivAt
#print axioms actualNativePhysicalGaugeMap_preservesForm
#print axioms actualNativePhysicalGauge_hamiltonianEquation
#print axioms exists_actualNativePhysicalSymplecticGauge
end CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
