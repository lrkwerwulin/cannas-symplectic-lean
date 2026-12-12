import CannasHarness.Chapter28ActualOriginalWholeStockSignedChart

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalWholeStockSignedChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualStockSingleAxisJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualOriginalWholeStockSignedChart

/-- A literal negative integer column gives the negative clock,
not the unsigned primitive loop. -/
theorem rawActualNegativeStockClock (t:ℝ) :
    integerTorusHom (fun _ : Fin 1↦fun _ : Fin 1↦(-2:ℤ)) (actualStockSingleAxisPhase (0:Fin 1) t) 0=
      Circle.exp (-4*Real.pi*t) := by
  have h := actualStockSingleAxisPhase_integerColumn (fun _ : Fin 1↦fun _ : Fin 1↦(-2:ℤ)) (0:Fin 1) t
  have e := congrFun h (0:Fin 1)
  change integerTorusHom (fun _ : Fin 1↦fun _ : Fin 1↦(-2:ℤ)) (actualStockSingleAxisPhase (0:Fin 1) t) 0=
    Circle.exp (2*Real.pi*(t*((-2:ℤ):ℝ))) at e
  rw [e]
  congr 1
  norm_num
  ring

local notation "K" => Fin 1
local notation "N" => Fin 2
local notation "Y" => K→ℝ
local notation "W" => K→ℂ
local notation "L" => K→Circle
local notation "G" => N→Circle
local notation "D" => CircleProductModel N
local notation "Dₗ" => CircleProductModel K
local notation "V" => Y×W
local notation "X" => L×V
local notation "Iₓ" => 𝓘(ℝ,Dₗ×V)
local notation "R" => actualStockTransverseRotation Y
local notation "eₐ" => actualStockMomentAxisInclude («Y»:=Y)
local instance rawStockAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance rawFreeAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace K
local instance rawMixedAtlas : ChartedSpace (Dₗ×V) X := prodChartedSpace Dₗ L V V

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- Actual original four-dimensional-model test interface: one
uncollapsed and one collapsed coordinate. Only original native tube,
action, moment, and center tensors are supplied; the precise
nonlinear native open chart and its signed scalar readouts are outputs. -/
theorem rawActualWholeOriginalOneFreeOneCollapsed
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (hη:ψ.IsSymplectic η)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (b:N→ℤ) (ξ:D) (r:L→*G)
    (e₀:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (hAxis:∀ l:L,(l,(0:V))∈e₀.source)
    (hAct:∀(l:L)(h:L)(x:X),x∈e₀.source→
      (l*x.1,R h x.2)∈e₀.source ∧ e₀ (l*x.1,R h x.2)=
        ψ.action (r l*integerTorusHom (fun n (_:K)↦b n) h) (e₀ x))
    (hFree:∀y:Y,
      let d : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (e₀:X→M) (1,0)
      Form.eval₂ η.form (e₀ (1,0)) (ψ.fundamental ξ (e₀ (1,0))) (d (0,(y,0)))=y 0)
    (hPos:
      let d : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (e₀:X→M) (1,0)
      0<Form.eval₂ η.form (e₀ (1,0)) (d (0,eₐ 0 1)) (d (0,eₐ 0 Complex.I))) :
    ∃ U:Set V,IsOpen U ∧ (0:V)∈U ∧ ∃ e:PartialDiffeomorph Iₓ Iₘ X M ∞,
      e.source=(univ:Set L)×ˢ U ∧ e.target⊆e₀.target ∧
      (∀l:L,e (l,0)=e₀ (l,0)) ∧
      ∀ x∈e.source,
        μ (e x) ξ=μ (e₀ (1,0)) ξ+x.2.1 0 ∧
        μ (e x) (actualStockPeriodExponentialJet (realIntegerLatticePoint b))=
          μ (e₀ (1,0)) (actualStockPeriodExponentialJet (realIntegerLatticePoint b))-
            Complex.normSq (x.2.2 0) := by
  have h0 (i:K) : i=0 := Subsingleton.elim i 0
  obtain ⟨U,hU,hz,e,hS,hT,hCenter,_,hread⟩ := exists_actualOriginalWholeStockSignedChart
    ψ η hη μ hμ (fun n (_:K)↦b n) (fun _ : K↦ξ) r e₀ hAxis hAct (ContinuousLinearEquiv.refl ℝ Y)
    (fun y j↦by rw [h0 j]; exact hFree y) (fun i↦by rw [h0 i];exact hPos)
  exact ⟨U,hU,hz,e,hS,hT,hCenter,fun x hx↦⟨(hread x hx).1 0,(hread x hx).2 0⟩⟩

#print axioms rawActualNegativeStockClock
#print axioms rawActualWholeOriginalOneFreeOneCollapsed
end CannasHarness.RawActualOriginalWholeStockSignedChart
