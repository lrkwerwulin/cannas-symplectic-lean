import CannasHarness.Chapter30ActualBandLiteralPairNativeProjections

/-! Native smooth universal property of the same literal
fiber product over the original physical orbit projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

section PointwiseLift

variable {ι G M N : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ} (hμ : Continuous μ)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "p_U" => (bookBandOrbitClass G : U₀ → BookBandOrbitQuotient G U₀)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- A literal same-original-projection lift with no model
or coordinate choices at the pointwise level. -/
def bookActualLiteralPairLift (u v : N → U) (h : ∀ x, p_U (u x) = p_U (v x)) : N → L :=
  fun x => ⟨(u x,v x),h x⟩

/-- The two literal physical representatives determine
this lift, even before imposing smoothness. -/
theorem book_actual_literal_pair_lift_unique (u v : N → U) (h : ∀ x, p_U (u x) = p_U (v x))
    (w : N → L) (h₁ : ∀ x, (w x).val.1 = u x) (h₂ : ∀ x, (w x).val.2 = v x) :
    w = bookActualLiteralPairLift hμ u v h := by
  funext x
  exact Subtype.ext (Prod.ext (h₁ x) (h₂ x))

end PointwiseLift

namespace BookActualNativeFiniteAnchoredPhaseCover

variable {ι G E F H V M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace G] [ChartedSpace V G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)

local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "S" => (A.literalFibrePairWindow)

local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IU₂" => (ModelWithCorners.prod IE IE)
local notation "IP" => (ModelWithCorners.prod IV IE)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "lift" => (bookActualLiteralPairLift (hInv:=hInv) (c:=c) (r:=r) hμ)

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
variable (I : ModelWithCorners ℝ E' H')

/-- Independently of any hypothesized smoothness of a map
into the pair carrier, its true joint phase along two native
smooth equal-projection legs is already smooth. At every
parameter the first native leg enters a real stock source;
literal saturation puts the other leg in the same source.
Use the actual local stock readout, not smoothness of the
lift being proved. The parameter model can have corners. -/
theorem literal_fibre_pair_division_along_native_legs
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (u v : N → U) (hp : ∀ x, p_U (u x) = p_U (v x))
    (hu : ContMDiff I IE ∞ u) (hv : ContMDiff I IE ∞ v) :
    ContMDiff I IV ∞ (fun x => A.literalFibreDivision (lift u v hp x)) := by
  have hg : ContMDiff IG IV ∞ (fun w : G×G => w.2*w.1⁻¹) :=
    book_actual_native_phase_division_smooth (G:=G) (V:=V) hMul hI
  intro x
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_band.1 (u x)
  let Z : Set N := u ⁻¹' (A.stockAt j).source
  have hZ : IsOpen Z := (A.stockAt j).toOpenPartialHomeomorph.open_source.preimage hu.continuous
  have hPair : MapsTo (fun y : N => (u y,v y)) Z ((A.stockAt j).source ×ˢ (A.stockAt j).source) :=
    fun y hy => (A.literal_fibre_pair_window_membership j (lift u v hp y)).mp hy
  have hr : ContMDiffOn I IV ∞ (fun y : N => A.literalFibreDivisionStockReadout j (u y,v y)) Z :=
    (A.literal_fibre_division_readout_native j hg).comp (hu.contMDiffOn.prodMk hv.contMDiffOn) hPair
  exact (hr.congr (fun y hy => A.literal_fibre_division_readout_exact j (lift u v hp y) hy)).contMDiffAt
    (hZ.mem_nhds hj)

local instance literalPairUniversalOriginalProduct : ChartedSpace (V×E) (G×U) :=
  prodChartedSpace V G E ↥U

/-- The canonical literal lift of the two native smooth
legs is native smooth for the ONE already constructed
pair atlas: it is the true action diffeomorphism composed
with (actual joint division, actual first representative). -/
theorem literal_fibre_pair_native_smooth_lift
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2))
    (u v : N → U) (hp : ∀ x, p_U (u x) = p_U (v x))
    (hu : ContMDiff I IE ∞ u) (hv : ContMDiff I IE ∞ v) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ContMDiff I IA ∞ (lift u v hp) := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  let J := A.literalFibrePairNativeActionDiffeomorph hMul hI hAct
  let f (x : N) : G×U := (A.literalFibreDivision (lift u v hp x),u x)
  have hf : ContMDiff I IP ∞ f :=
    (A.literal_fibre_pair_division_along_native_legs I hMul hI u v hp hu hv).prodMk hu
  have hJ : ContMDiff IP IA ∞ J := by
    simpa only [modelWithCornersSelf_prod] using J.contMDiff
  have hEq : lift u v hp = (fun x => J (f x)) := by
    funext x
    exact Subtype.ext (Prod.ext rfl (A.literal_fibre_division_acts (lift u v hp x)).symm)
  exact Eq.mpr (congrArg (fun f' : N → L => ContMDiff I IA ∞ f') hEq) (hJ.comp hf)

/-- Native smoothness into the literal fiber product is
detected by its two original native projections. No claim
about the differential of its inclusion is needed. -/
theorem literal_fibre_pair_native_smooth_iff_projections
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (f : N → L) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ContMDiff I IA ∞ f ↔
      ContMDiff I IE ∞ (fun x => (f x).val.1) ∧ ContMDiff I IE ∞ (fun x => (f x).val.2) := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  constructor
  · intro hf
    obtain ⟨h₁,h₂⟩ := A.literal_fibre_pair_native_projections hMul hI hAct
    exact ⟨h₁.comp hf,h₂.comp hf⟩
  · rintro ⟨h₁,h₂⟩
    let u (x : N) : U := (f x).val.1
    let v (x : N) : U := (f x).val.2
    let hp (x : N) : p_U (u x) = p_U (v x) := (f x).property
    have he : f = lift u v hp := funext (fun x => Subtype.ext (Prod.eta (f x).val).symm)
    exact Eq.mpr (congrArg (fun f' : N → L => ContMDiff I IA ∞ f') he)
      (A.literal_fibre_pair_native_smooth_lift I hMul hI hAct u v hp h₁ h₂)

/-- Smooth universal property on the genuine literal pair
product of the original projection. The projections recover
the prescribed legs exactly and enforce uniqueness even
among arbitrary maps with those two legs. -/
theorem literal_fibre_pair_native_smooth_lift_unique
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2))
    (u v : N → U) (hp : ∀ x, p_U (u x) = p_U (v x))
    (hu : ContMDiff I IE ∞ u) (hv : ContMDiff I IE ∞ v) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ∃! f : N → L, ContMDiff I IA ∞ f ∧
      (∀ x, (f x).val.1 = u x) ∧ (∀ x, (f x).val.2 = v x) := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  exact ⟨lift u v hp,⟨A.literal_fibre_pair_native_smooth_lift I hMul hI hAct u v hp hu hv,
    fun _ => rfl,fun _ => rfl⟩,
    fun f hf => book_actual_literal_pair_lift_unique hμ u v hp f hf.2.1 hf.2.2⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
