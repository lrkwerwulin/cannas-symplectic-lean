import CannasHarness.Chapter28ActualStockSingleAxisJet
import CannasHarness.Chapter27ActualLocalPullbackSmooth
import CannasHarness.Chapter28ActualMomentRestrictionAlongTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualOriginalTransverseHamiltonian
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualPullback
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualStockSingleAxisJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus

section Native
variable {G D E M V:Type}
  [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I𝒱" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "A₂" => (V [⋀^Fin 2]→L[ℝ]ℝ)

/-- The exact transverse pullback of the actual original native tensor. -/
def actualOriginalTransverseTensor (η:SymplecticForm E M) (f:V→M) : V→A₂ :=
  Form.pullback (E:=V) (F:=E) f η.form

omit [FiniteDimensional ℝ V] in
theorem actualOriginalTransverseTensor_eval (η:SymplecticForm E M) (f:V→M) (x u v:V) :
    let Df : V→L[ℝ]E := mfderiv I𝒱 Iₘ f x
    actualOriginalTransverseTensor η f x ![u,v]=Form.eval₂ η.form (f x) (Df u) (Df v) := by
  let Df : V→L[ℝ]E := mfderiv I𝒱 Iₘ f x
  change η.form (f x) (Df ∘ ![u,v])=η.form (f x) ![Df u,Df v]
  apply congrArg (η.form (f x))
  funext i
  fin_cases i <;> rfl

theorem actualOriginalTransverseTensor_smooth
    (η:SymplecticForm E M) (f:V→M) (U:Set V) (hU:IsOpen U)
    (hf:ContMDiffOn I𝒱 Iₘ ∞ f U) :
    ContDiffOn ℝ ∞ (actualOriginalTransverseTensor η f) U := fun x hx↦
  (actual_local_pullback_contDiffAt η.form η.isSymplectic.1 f hU hf x hx).contDiffWithinAt

omit [FiniteDimensional ℝ V] in
/-- Covariance is from the literal action and the actual derivative of
the original transverse equivariance germ. We do not impose an
invariant two-form on the transverse model. -/
theorem actualOriginalTransverseTensor_preserved
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (hη:ψ.IsSymplectic η)
    (f:V→M) (U:Set V) (hU:IsOpen U) (hf:ContMDiffOn I𝒱 Iₘ ∞ f U)
    (g:G) (R:V≃L[ℝ]V) (x:V) (hx:x∈U) (hRx:R x∈U)
    (hEq:∀y∈U,f (R y)=ψ.action g (f y)) (u v:V) :
    actualOriginalTransverseTensor η f (R x) ![R u,R v]=actualOriginalTransverseTensor η f x ![u,v] := by
  let act : M→M := ψ.action g
  let J : E→L[ℝ]E := mfderiv Iₘ Iₘ act (f x)
  let A : V→L[ℝ]E := mfderiv I𝒱 Iₘ f x
  let B : V→L[ℝ]E := mfderiv I𝒱 Iₘ f (R x)
  have sD : HasMFDerivAt I𝒱 Iₘ f x A :=
    ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
  have RsD : HasMFDerivAt I𝒱 Iₘ f (R x) B :=
    ((hf.contMDiffAt (hU.mem_nhds hRx)).mdifferentiableAt (by simp)).hasMFDerivAt
  have Ra : HasMFDerivAt I𝒱 I𝒱 (R:V→V) x R.toContinuousLinearMap :=
    R.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have ja : HasMFDerivAt Iₘ Iₘ act (f x) J :=
    ((actualSmoothAction_element_contMDiff ψ g).mdifferentiableAt (by simp)).hasMFDerivAt
  have hLR : f∘(R:V→V)=ᶠ[𝓝 x] act∘f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hEq y hy
  have hxEq : B.comp R.toContinuousLinearMap=J.comp A :=
    (((RsD.comp x Ra).congr_of_eventuallyEq hLR.symm).mfderiv.symm).trans (ja.comp x sD).mfderiv
  have hBu : B (R u)=J (A u) := congrArg (fun L:V→L[ℝ]E↦L u) hxEq
  have hBv : B (R v)=J (A v) := congrArg (fun L:V→L[ℝ]E↦L v) hxEq
  rw [actualOriginalTransverseTensor_eval,actualOriginalTransverseTensor_eval]
  change Form.eval₂ η.form (f (R x)) (B (R u)) (B (R v))=Form.eval₂ η.form (f x) (A u) (A v)
  rw [hBu,hBv,hEq x hx]
  exact actualSmoothAction_preservesEval₂ ψ η.form hη g (f x) (A u) (A v)

omit [FiniteDimensional ℝ V] in
theorem actualOriginalTransverseMoment_smooth
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (f:V→M) (U:Set V) (hf:ContMDiffOn I𝒱 Iₘ ∞ f U) (ξ:D) :
    ContDiffOn ℝ ∞ (fun x:V↦μ (f x) ξ) U :=
  (((ContinuousLinearMap.apply ℝ ℝ ξ).contDiff.contMDiff.comp hμ.smooth).comp_contMDiffOn hf).contDiffOn

omit [FiniteDimensional ℝ V] in
/-- Precisely the original Hamiltonian sign, evaluated after native
transverse pullback; no finite-dimensional moment lane is supplied. -/
theorem actualOriginalTransverseMoment_fderiv
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (f:V→M) (U:Set V) (hU:IsOpen U) (hf:ContMDiffOn I𝒱 Iₘ ∞ f U)
    (ξ:D) (x:V) (hx:x∈U) (v:V) :
    let J : V→L[ℝ]E := mfderiv I𝒱 Iₘ f x
    fderiv ℝ (fun p:V↦μ (f p) ξ) x v=
      Form.eval₂ η.form (f x) (ψ.fundamental ξ (f x)) (J v) := by
  let F : M→ℝ := fun p↦μ p ξ
  let J : V→L[ℝ]E := mfderiv I𝒱 Iₘ f x
  have hF : ContMDiff Iₘ Iᵣ ∞ F := (ContinuousLinearMap.apply ℝ ℝ ξ).contDiff.contMDiff.comp hμ.smooth
  have hxD := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hD := congrArg (fun L:V→L[ℝ]ℝ↦L v)
    (mfderiv_comp x (hF.mdifferentiableAt (x:=f x) (by simp)) hxD)
  change (mfderiv I𝒱 Iᵣ (F∘f) x : V→L[ℝ]ℝ) v=
    (mfderiv Iₘ Iᵣ F (f x):E→L[ℝ]ℝ) (J v) at hD
  rw [mfderiv_eq_fderiv] at hD
  exact hD.trans (hμ.hamiltonian ξ (f x) (J v))
end Native

section Active
variable {N K Y E M:Type} [Fintype N] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "V" => (Y×(K→ℂ))
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "I𝒱" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "R" => actualStockTransverseRotation Y
local notation "eₐ" => actualStockMomentAxisInclude (Y:=Y)
local notation "dₐ" => actualStockMomentAxisProject (Y:=Y)
local instance nativeStockPhaseAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- The signed scalar model hypothesis for *every* true active coordinate
is now derived directly from the actual original symplectic action and
its own moment map, using the exact calibrated stock integer axes. -/
theorem actualOriginalStockTransverseMoment_active
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (B:N→K→ℤ) (f:V→M) (U:Set V) (hU:IsOpen U) (hf:ContMDiffOn I𝒱 Iₘ ∞ f U)
    (hEq:∀c:K→Circle,∀x∈U,f (R c x)=ψ.action (integerTorusHom B c) (f x))
    (i:K) (x:V) (hx:x∈U) (v:V) :
    let ξ := actualStockPeriodExponentialJet (realIntegerLatticePoint (fun n↦B n i))
    fderiv ℝ (fun q:V↦μ (f q) ξ) x v=
      actualOriginalTransverseTensor η f x ![(2*Real.pi)•eₐ i (Complex.I*dₐ i x),v] := by
  dsimp only
  rw [actualOriginalTransverseMoment_fderiv ψ η μ hμ f U hU hf _ x hx v,actualOriginalTransverseTensor_eval]
  let ξ : D := actualStockPeriodExponentialJet (realIntegerLatticePoint (fun n↦B n i))
  let J : V→L[ℝ]E := mfderiv I𝒱 Iₘ f x
  let vel : V := (2*Real.pi)•eₐ i (Complex.I*dₐ i x)
  change Form.eval₂ η.form (f x) (ψ.fundamental ξ (f x)) (J v)=
    Form.eval₂ η.form (f x) (J vel) (J v)
  exact congrArg (fun u:E↦Form.eval₂ η.form (f x) u (J v))
    (actualStockOriginalSingleAxisGenerator ψ B f U hU hf hEq i x hx).symm
end Active

#print axioms actualOriginalTransverseTensor_smooth
#print axioms actualOriginalTransverseTensor_preserved
#print axioms actualOriginalTransverseMoment_fderiv
#print axioms actualOriginalStockTransverseMoment_active
end CannasHarness.Chapter28ActualOriginalTransverseHamiltonian
