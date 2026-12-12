import CannasHarness.Chapter30ActualCircleMoserCompleteFixedZero

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
open Ch27NativeCompactFlow

variable {δ ε : ℝ} {G F Z : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z] [T2Space Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IP" => 𝓘(ℝ,(F×ℝ)×ℝ)
local notation "N" => Z×nativeMomentInterval δ
local notation "L" => N×ℝ

local instance (priority := 10) rawMoserClockBase : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)
local instance (priority := 10) rawMoserClockProd : ChartedSpace ((F×ℝ)×ℝ) L :=
  prodChartedSpace (F×ℝ) N ℝ ℝ
local instance rawMoserClockBaseMani : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) IR) ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
local instance rawMoserClockProdMani : IsManifold IP ∞ L := by
  have h : IsManifold (ModelWithCorners.prod IH IR) ∞ L := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

theorem raw_actual_compact_moser_flow_real_clock_and_zero_fixed
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (ht₀ : t₀.val=0)
    (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε) :
    let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
    ∃ Q : ActualNativeCompleteFlow V, ContMDiff (ModelWithCorners.prod IP IR) IP ∞ Q.eval ∧
      (∀ (q : L) (s : ℝ), ((Q.eval (q,s)).1.2:ℝ)=(q.1.2:ℝ)) ∧
      (∀ (q : L), |(q.1.2:ℝ)|≤ε/4 → q.2∈Ioo (-1/4:ℝ) (5/4) →
        ∀ s : ℝ, q.2+s∈Ioo (-1/4:ℝ) (5/4) → (Q.eval (q,s)).2=q.2+s) ∧
      (∀ (z : Z) (r : ℝ), r∈Ioo (-1/4:ℝ) (5/4) → ∀ s : ℝ,
        r+s∈Ioo (-1/4:ℝ) (5/4) → Q.eval (((z,t₀),r),s)=((z,t₀),r+s)) := by
  obtain ⟨Q,hQ⟩ := exists_actual_circle_moser_suspension_complete_flow φ Γ σ P t₀ h
  exact ⟨Q,hQ,actual_native_circle_moser_complete_flow_preserves_moment φ Γ σ P t₀ h Q,
    actual_native_circle_moser_complete_flow_clock_translation φ Γ σ P t₀ h Q,
    actual_native_circle_moser_complete_flow_fixes_original_zero φ Γ σ P t₀ ht₀ h Q⟩

#print axioms raw_actual_compact_moser_flow_real_clock_and_zero_fixed
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
