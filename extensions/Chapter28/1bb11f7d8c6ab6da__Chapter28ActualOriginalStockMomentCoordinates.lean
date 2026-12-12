import CannasHarness.Chapter28ActualOriginalTransverseHamiltonian
import CannasHarness.Chapter28ActualSimultaneousStockMomentCoordinates

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric ContinuousAlternatingMap
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalStockMomentCoordinates
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Chapter28ActualOriginalTransverseHamiltonian
open CannasHarness.Chapter28ActualSimultaneousStockMomentCoordinates

variable {N K J Y E M:Type} [Fintype N] [Fintype K] [DecidableEq K] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "W" => (K→ℂ)
local notation "V" => Y×W
local notation "V'" => (J→ℝ)×W
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "C" => (K→Circle)
local notation "I𝒱" => 𝓘(ℝ,V)
local notation "I𝒱'" => 𝓘(ℝ,V')
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "R" => actualStockTransverseRotation Y
local notation "R'" => actualStockTransverseRotation (J→ℝ)
local notation "eₐ" => actualStockMomentAxisInclude (Y:=Y)
local instance nativeStockPhaseAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- The actual original value of the chosen free period components. -/
def actualOriginalStockFreeReadout (μ:M→D→L[ℝ]ℝ) (f:V→M) (ξ:J→D) (x:V) : J→ℝ :=
  fun j↦μ (f x) (ξ j)

/-- Starting with a genuinely equivariant native transverse map and
two signed center tensor conditions, construct the actual nonlinear
coordinate change for the original manifold's own moment map.
Both the active model equations and the free component derivatives
are obtained via original native differentiation, not premises.
This is intentionally before the whole-orbit product chart assembly. -/
theorem exists_actualOriginalStockTransverseMomentCoordinates
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (hη:ψ.IsSymplectic η)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (B:N→K→ℤ) (ξ:J→D) (f:V→M) (U:Set V) (hU:IsOpen U) (h0:(0:V)∈U)
    (hf:ContMDiffOn I𝒱 Iₘ ∞ f U)
    (hStable:∀c:C,∀x∈U,R c x∈U)
    (hEq:∀c:C,∀x∈U,f (R c x)=ψ.action (integerTorusHom B c) (f x))
    (P:Y≃L[ℝ](J→ℝ))
    (hFree:∀(y:Y)(j:J),
      let d : V→L[ℝ]E := mfderiv I𝒱 Iₘ f 0
      Form.eval₂ η.form (f 0) (ψ.fundamental (ξ j) (f 0)) (d (y,0))=P y j)
    (hPos:∀i:K,
      let d : V→L[ℝ]E := mfderiv I𝒱 Iₘ f 0
      0<Form.eval₂ η.form (f 0) (d (eₐ i 1)) (d (eₐ i Complex.I))) :
    ∃ r>0,∃ e:PartialDiffeomorph I𝒱 I𝒱' V V' ∞,
      e.source=ball 0 r ∧ e.source⊆U ∧ (e 0:V')=0 ∧ (e.symm 0:V)=0 ∧
      (∀c:C,∀x∈e.source,R c x∈e.source ∧ e (R c x)=R' c (e x)) ∧
      (∀c:C,∀y∈e.target,R' c y∈e.target ∧ e.symm (R' c y)=R c (e.symm y)) ∧
      ∀y∈e.target,
        (∀j:J,μ (f (e.symm y)) (ξ j)=μ (f 0) (ξ j)+y.1 j) ∧
        ∀i:K,let v := actualStockPeriodExponentialJet (realIntegerLatticePoint (fun n↦B n i))
             μ (f (e.symm y)) v=μ (f 0) v-Complex.normSq (y.2 i) := by
  let Ω := actualOriginalTransverseTensor η f
  let F := actualOriginalStockFreeReadout μ f ξ
  let v : K→D := fun i↦actualStockPeriodExponentialJet (realIntegerLatticePoint (fun n↦B n i))
  let H : K→V→ℝ := fun i p↦μ (f p) (v i)
  have hΩ : ContDiffOn ℝ ∞ Ω U := actualOriginalTransverseTensor_smooth η f U hU hf
  have hΩInv (c:C) (x:V) (hx:x∈U) (u w:V) : Ω (R c x) ![R c u,R c w]=Ω x ![u,w] :=
    actualOriginalTransverseTensor_preserved ψ η hη f U hU hf (integerTorusHom B c) (R c) x hx
      (hStable c x hx) (hEq c) u w
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_pi.mpr
    (fun j↦actualOriginalTransverseMoment_smooth ψ η μ hμ f U hf (ξ j))
  have hFInv (c:C) (x:V) (hx:x∈U) : F (R c x)=F x := by
    funext j
    change μ (f (R c x)) (ξ j)=μ (f x) (ξ j)
    rw [hEq c x hx]
    exact (hμ.equivariant (integerTorusHom B c) (f x) (ξ j)).trans
      (congrArg (μ (f x)) (actualAbelianAdjointAtOne_apply (integerTorusHom B c)⁻¹ (ξ j)))
  have hL (y:Y) : fderiv ℝ F 0 (y,0)=P y := by
    funext j
    let proj : (J→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
    have hF0 := ((hF.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    have hS := proj.hasFDerivAt.comp (0:V) hF0
    have hX := congrArg (fun q:V→L[ℝ]ℝ↦q (y,0)) hS.fderiv
    change fderiv ℝ (fun x:V↦μ (f x) (ξ j)) 0 (y,0)=(fderiv ℝ F 0 (y,0)) j at hX
    exact hX.symm.trans ((actualOriginalTransverseMoment_fderiv ψ η μ hμ f U hU hf (ξ j) 0 h0
      (y,0)).trans (hFree y j))
  have hS (i:K) : 0<Ω 0 ![eₐ i 1,eₐ i Complex.I] := by
    change 0<actualOriginalTransverseTensor η f 0 ![eₐ i 1,eₐ i Complex.I]
    rw [actualOriginalTransverseTensor_eval]
    exact hPos i
  have hH (i:K) : ContDiffOn ℝ ∞ (H i) U :=
    actualOriginalTransverseMoment_smooth ψ η μ hμ f U hf (v i)
  have hAH (i:K)(x:V)(hx:x∈U)(w:V) :
      fderiv ℝ (H i) x w=Ω x ![(2*Real.pi)•eₐ i (Complex.I*(actualStockMomentAxisProject i x)),w] :=
    actualOriginalStockTransverseMoment_active ψ η μ hμ B f U hU hf hEq i x hx w
  letI : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  obtain ⟨r,hr,e,hSrc,hSU,he0,he0',heq,hinv,_,hRead⟩ := exists_actualSimultaneousStockMomentCoordinates
    U hU h0 Ω hΩ hΩInv F hF hFInv P hL H hH (fun _↦2*Real.pi)
    (fun _↦mul_pos (by norm_num) Real.pi_pos) hS hAH
  refine ⟨r,hr,e,hSrc,hSU,he0,he0',heq,hinv,?_⟩
  intro y hy
  have h := hRead y hy
  exact ⟨fun j↦congrFun h.1 j,h.2⟩

#print axioms exists_actualOriginalStockTransverseMomentCoordinates
end CannasHarness.Chapter28ActualOriginalStockMomentCoordinates
