import CannasHarness.Chapter30ActualFixedOrbitProjectionCalculus
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The true clock slice of the actual signed ambient coupling. The
ambient map and its full native tensor identity are explicit inputs,
with the sign in §30.2. Their restriction is proved by the actual
chain rule and the derivative of the constant-clock inclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

section FixedClockJet
variable {E Y X C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace C] [ChartedSpace Y C]

/-- The literal fixed-clock embedding has zero clock jet on each
vector, not just on the action orbit directions. -/
theorem book_native_fixed_clock_product_mfderiv (t : C) (x : X) (u : E) :
    mfderiv 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,Y)) (fun z : X => (z,t)) x u = (u,0) := by
  have h := (hasMFDerivAt_id (I:=𝓘(ℝ,E)) x).prodMk
    (hasMFDerivAt_const (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,Y)) t x)
  exact congrArg (fun A : E →L[ℝ] E × Y => A u) h.mfderiv

end FixedClockJet

/-- The literal finite list of real marked clock coordinates. -/
abbrev BookActualClockCoordinates (J : Type*) := J → ℝ

/-- The actual zero-centred ball, with its stock open-subtype atlas. -/
abbrev bookActualClockOpens (Y : Type*) [NormedAddCommGroup Y] (r : ℝ) : Opens Y :=
  ⟨Metric.ball 0 r,Metric.isOpen_ball⟩

section Physical
variable {ι G E F M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι} {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,(BookActualClockCoordinates ι))
local notation "IN" => 𝓘(ℝ,F×(BookActualClockCoordinates ι))
variable [ChartedSpace F ↥(bookMomentLevelAction μ hInv c)] (P : BookActualMomentBandHomeo μ hInv c r)
local instance : ChartedSpace (F×(BookActualClockCoordinates ι)) (↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) := prodChartedSpace F (↥(bookMomentLevelAction μ hInv c))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Forget only the open-band subtype, not the original ambient
point or the already constructed topological comparison. -/
def bookActualPhysicalBandAmbient (q : (↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))) : M := (P.physical q).val


/-- The precise evaluation interface for the native all-rank signed
coupling: old ambient normal form and the old exact tensor evaluation
supply these fields together. Here κᵢ is the evaluated curvature
coefficient (the original source uses dαᵢ); no quotient descent is
supplied by this input. -/
structure BookActualSignedCouplingEval
    (Ω : BookNativeTwoForm E M) (β : BookNativeTwoForm F ↥(bookMomentLevelAction μ hInv c))
    (α : ι → ↥(bookMomentLevelAction μ hInv c) → F →L[ℝ] ℝ) (κ : ι → BookNativeTwoForm F ↥(bookMomentLevelAction μ hInv c)) : Prop where
  smoothPhysical : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P)
  fullTensor : ∀ (q : (↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))) (v : Fin 2 → F × (BookActualClockCoordinates ι)),
    bookNativeTwoPullback (E:=F×(BookActualClockCoordinates ι)) (F:=E) (bookActualPhysicalBandAmbient P) Ω q v =
      β q.1 (fun j => (v j).1) + ∑ i,
        (α i q.1 (v 0).1 * (v 1).2 i - (v 0).2 i * α i q.1 (v 1).1 -
          (q.2:(BookActualClockCoordinates ι)) i * κ i q.1 (fun j => (v j).1))

variable {Ω : BookNativeTwoForm E M} {β : BookNativeTwoForm F ↥(bookMomentLevelAction μ hInv c)}
  {α : ι → ↥(bookMomentLevelAction μ hInv c) → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F ↥(bookMomentLevelAction μ hInv c)}
  (K : BookActualSignedCouplingEval P Ω β α κ)

include K in
/-- On the same fixed physical clock the mixed terms vanish. The
horizontal term has the book's minus sign, not the opposite sign. -/
theorem book_actual_physical_fixed_clock_signed_tensor (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :
    bookNativeTwoPullback (E:=F) (F:=E) (fun z : ↥(bookMomentLevelAction μ hInv c) => (P.physical (z,t)).val) Ω =
      β - ∑ i, (t:(BookActualClockCoordinates ι)) i • κ i := by
  let f : ↥(bookMomentLevelAction μ hInv c) → (↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) := fun z => (z,t)
  let g : (↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) → M := bookActualPhysicalBandAmbient P
  have hf : ContMDiff IF IN ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hg : ContMDiff IN IE ∞ g := K.smoothPhysical
  change bookNativeTwoPullback (E:=F) (F:=E) (g ∘ f) Ω = _
  rw [book_native_two_pullback_comp (E:=F) (F:=F×(BookActualClockCoordinates ι)) (H:=E) f g (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
  funext z
  ext v
  have hV : (fun j => mfderiv IF IN f z (v j)) = (fun j => (v j,0)) := by
    rw [modelWithCornersSelf_prod]
    exact funext fun j => book_native_fixed_clock_product_mfderiv t z (v j)
  change bookNativeTwoPullback (E:=F×(BookActualClockCoordinates ι)) (F:=E) g Ω (z,t) (fun j => mfderiv IF IN f z (v j)) = _
  rw [hV,K.fullTensor]
  simp [Finset.sum_apply,sub_eq_add_neg,← Finset.sum_neg_distrib,smul_eq_mul]

end Physical
end Cannas.ActualBookNearbyFree
