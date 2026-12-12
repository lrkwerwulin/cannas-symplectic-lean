import CannasHarness.Chapter28ActualStockNativePeriodMomentCone
import CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockMomentActiveNormalMatch
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice
open CannasHarness.Chapter28ActualStockNativePeriodMomentCone
open CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
open CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis
open CannasHarness.Chapter28StockConnectedStabilizerExponential
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter29StandardCircleProductManifold

section FiniteHalfspaces
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (normal : I→D) (bound : I→ℝ) (q : D→L[ℝ]ℝ)

/-- The index subtype is made from ALL exact active rows of the
actual finite presentation at the original point, including the
empty type at genuine interior points. -/
def actualMomentActiveRows := {i : I // q (normal i)=bound i}

theorem actualFiniteMomentHalfspace_active_germ [Finite I]
    (Δ : Set (D→L[ℝ]ℝ)) (hΔ : ∀ x, x∈Δ ↔ ∀i : I,x (normal i)≤bound i)
    (hq : q∈Δ) :
    ∃ U : Set (D→L[ℝ]ℝ),IsOpen U ∧ (0 : D→L[ℝ]ℝ)∈U ∧
      ∀ ξ∈U,q+ξ∈Δ ↔ ξ∈actualMarkedMomentCone
        (fun i : actualMomentActiveRows normal bound q↦normal i.val) := by
  let J := {i : I // q (normal i)≠bound i}
  let U : Set (D→L[ℝ]ℝ) := ⋂ i : J,{ξ | (q+ξ) (normal i.val)<bound i.val}
  have hO : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ (normal i.val)).continuous.comp
      (continuous_const.add continuous_id)) continuous_const
  have hU : (0 : D→L[ℝ]ℝ)∈U := by
    apply Set.mem_iInter.mpr
    intro i
    have hle := (hΔ q).mp hq i.val
    change (q+0) (normal i.val)<bound i.val
    simpa only [add_zero] using lt_of_le_of_ne hle i.property
  refine ⟨U,hO,hU,?_⟩
  intro ξ hξ
  rw [hΔ]
  change (∀ i : I,(q+ξ) (normal i)≤bound i) ↔
    ∀ i : actualMomentActiveRows normal bound q,ξ (normal i.val)≤0
  constructor
  · intro h i
    have hle := h i.val
    have h0 : q (normal i.val)=bound i.val := i.property
    rw [add_apply,h0] at hle
    linarith
  · intro h i
    by_cases he : q (normal i)=bound i
    · rw [add_apply,he]
      have hle := h ⟨i,he⟩
      change ξ (normal i)≤0 at hle
      linarith
    · exact ((Set.mem_iInter.mp hξ) (⟨i,he⟩ : J)).le

end FiniteHalfspaces

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "T" => (Fin n→Circle)
local notation "V" => (Fin n→ℝ)
local notation "B" => CircleProductModel (Fin n)
local notation "VD" => (V→L[ℝ]ℝ)
local notation "BD" => (B→L[ℝ]ℝ)
local instance stockCharts : ChartedSpace B T := standardCircleProductChartedSpace (Fin n)
variable (ψ : SmoothAction (CircleProductModel (Fin n)) (Fin n→Circle) E M) (p : M)
local notation "P" => fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))
local notation "L" => actualOriginalStockNativePeriodLattice ψ p
local notation "δ" => actualOriginalStockMomentDualEquiv

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualOriginalStockStabilizer_closed :
    IsClosed ((ψ.stabilizer p : Subgroup T) : Set T) :=
  isClosed_eq (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous continuous_const

variable [CompactSpace M]

omit [T2Space M] in
/-- Equality of the true marked native cone with the exact local
cone of all active outward normals of the same finite-halfspace carrier. -/
theorem actualOriginalStockMomentGermActiveRows_cone_eq
    {J I : Type} [Finite I]
    (b : Basis J ℤ L) (μ : M→BD) (hμ : Continuous μ)
    (U : Set BD) (hU : IsOpen U) (hU0 : (0:BD)∈U)
    (W : Set M) (hW : IsOpen W) (hFiber : μ ⁻¹' ({μ p}:Set BD)⊆W)
    (hLocal : ∀ η∈U, μ p+η∈μ '' W ↔ ∀j : J,η (b j).val.val≤0)
    (normal : I→V) (bound : I→ℝ)
    (hΔ : ∀ x : VD, x∈range (δ ∘ μ) ↔ ∀ i : I,x (normal i)≤bound i) :
    actualMarkedMomentCone (fun j : J↦stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val)=
      actualMarkedMomentCone (fun i : actualMomentActiveRows normal bound (δ (μ p))↦normal i.val) := by
  let A := actualMomentActiveRows normal bound (δ (μ p))
  let u : J→V := fun j↦stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val
  let v : A→V := fun i↦normal i.val
  obtain ⟨U₁,hU₁,h10,h₁⟩ := actualOriginalStockMomentGerm_transport ψ p b μ hμ U hU hU0 W hW hFiber hLocal
  have hq : δ (μ p)∈range (δ ∘ μ) := ⟨p,rfl⟩
  obtain ⟨U₂,hU₂,h20,h₂⟩ := actualFiniteMomentHalfspace_active_germ normal bound (δ (μ p))
    (range (δ ∘ μ)) hΔ hq
  have hG : (fun ξ : VD↦ξ∈actualMarkedMomentCone u) =ᶠ[𝓝 0]
      (fun ξ : VD↦ξ∈actualMarkedMomentCone v) := by
    filter_upwards [hU₁.mem_nhds h10,hU₂.mem_nhds h20] with ξ hξ hη
    exact propext ((h₁ ξ hξ).symm.trans (h₂ ξ hη))
  exact actualMarkedMomentCone_eq_of_germ u v hG

/-- The native original moment-normal cone and full real line
space give the EXACT span of the actual active outward normals
of the same marked global finite-halfspace carrier. In particular,
no equality of the two moment cones or stabilizer spaces is an input. -/
theorem actualOriginalStockMomentGermActiveRows_span
    {J I : Type} [Finite I]
    (b : Basis J ℤ L) (μ : M→BD) (hμ : Continuous μ)
    (U : Set BD) (hU : IsOpen U) (hU0 : (0:BD)∈U)
    (W : Set M) (hW : IsOpen W) (hFiber : μ ⁻¹' ({μ p}:Set BD)⊆W)
    (hLocal : ∀ η∈U, μ p+η∈μ '' W ↔ ∀j : J,η (b j).val.val≤0)
    (normal : I→V) (bound : I→ℝ)
    (hΔ : ∀ x : VD, x∈range (δ ∘ μ) ↔ ∀ i : I,x (normal i)≤bound i) :
    P=Submodule.span ℝ
      (range fun i : actualMomentActiveRows normal bound (δ (μ p))↦normal i.val) := by
  have hC := actualOriginalStockMomentGermActiveRows_cone_eq ψ p b μ hμ U hU hU0 W hW hFiber hLocal normal bound hΔ
  have hS := actualMarkedMomentCone_eq_implies_same_normal_span _ _ hC
  exact (actualClosedStabilizer_prescribed_period_basis_spans (ψ.stabilizer p)
    (actualOriginalStockStabilizer_closed ψ p) (actualOriginalStockPeriodBasis ψ p b)).trans hS

omit [CompactSpace M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Once actual connectedness is supplied by the original full
stabilizer theorem, the span comparison determines the same
embedded subgroup, not merely its Lie algebra or an isomorphism. -/
theorem actualOriginalStockStabilizer_eq_exp_of_span
    (P' : Submodule ℝ V) (hP : P=P') (hConn : IsConnected ((ψ.stabilizer p : Subgroup T):Set T)) :
    ((ψ.stabilizer p : Subgroup T):Set T)=actualTorusPeriodization '' (P':Set V) := by
  have he := stockConnectedStabilizer_eq_line_exponential (ψ.stabilizer p)
    (actualOriginalStockStabilizer_closed ψ p) hConn
  have hs := congrArg SetLike.coe he
  change ((ψ.stabilizer p : Subgroup T):Set T)=actualTorusPeriodization '' (P:Set V) at hs
  rwa [hP] at hs

end CannasHarness.Chapter28ActualStockMomentActiveNormalMatch
