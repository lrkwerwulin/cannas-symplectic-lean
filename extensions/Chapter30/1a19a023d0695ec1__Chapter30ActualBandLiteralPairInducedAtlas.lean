import CannasHarness.Chapter30ActualBandLiteralPairNativeActionCharts

/-! The already verified action homeomorphism induces a native
atlas on the literal inherited pair carrier. The actual stock
pair product charts are native for exactly this structure. -/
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
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IP" => (ModelWithCorners.prod IV IE)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "fA" => (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=c) (r:=r) hμ)
variable (j : ↥A.centers)
local notation "J" => (A.chart j)
local notation "X" => (O j.val × (G×G))
local notation "Z" => (G×W j.val)
local notation "Cj" => (A.literalFibrePairStockCoordinates j)
local notation "IA" => 𝓘(ℝ,V×E)

local instance literalPairOriginalNativeProductChartedSpace : ChartedSpace (V×E) (G×U) :=
  prodChartedSpace V G E ↥U

private def literalPairOriginalProductHomeomorph
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) : (G×U) ≃ₜ L := by
  have hg : ContMDiff IG IV ∞ (fun w : G×G => w.2*w.1⁻¹) :=
    book_actual_native_phase_division_smooth (G:=G) (V:=V) hMul hI
  exact A.literalFibrePairHomeomorph hAct hg.continuous

/-- Pull back the existing native product atlas through the
verified canonical action-relation homeomorphism, using the
same inherited topology on the literal pair subtype. -/
@[implicit_reducible] def literalFibrePairInducedAtlas
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) : ChartedSpace (V×E) L :=
  CannasHarness.Smooth.Ch09TransportedAtlas.chartedSpace (A:=L) (B:=(G×U))
    (literalPairOriginalProductHomeomorph A hMul hI hAct).symm (ContinuousLinearEquiv.refl ℝ (V×E))

/-- The actual action relation map is a native diffeomorphism
for this induced structure on the literal pair carrier. -/
def literalFibrePairNativeActionDiffeomorph
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    Diffeomorph IA IA (G×U) L ∞ := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  exact (CannasHarness.Smooth.Ch09TransportedAtlas.diffeomorph (A:=L) (B:=(G×U))
    (literalPairOriginalProductHomeomorph A hMul hI hAct).symm (ContinuousLinearEquiv.refl ℝ (V×E))).symm

theorem literal_fibre_pair_native_action_exact
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (w : G×U) (z : L) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    let e := A.literalFibrePairNativeActionDiffeomorph hMul hI hAct
    (e w).val = (w.2,aU w.1 w.2) ∧ e.symm z = (A.literalFibreDivision z,z.val.1) :=
  ⟨rfl,rfl⟩

theorem literal_fibre_pair_induced_manifold
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) [IsManifold IV ∞ G] [IsManifold IE ∞ M] :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    IsManifold IA ∞ L := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  letI : IsManifold IE ∞ (↥U) := inferInstance
  letI : IsManifold IA ∞ (G×U) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I:=IV) (I':=IE) G (↥U)
  exact CannasHarness.Smooth.Ch09TransportedAtlas.manifold (A:=L) (B:=(G×U))
    (literalPairOriginalProductHomeomorph A hMul hI hAct).symm (ContinuousLinearEquiv.refl ℝ (V×E))

/-- Compatibility with the actually constructed atlas is
checked for the literal old product coordinates themselves,
not by declaring each pair patch to have a separate structure.
Both directions go through the true G×W_j using the verified
native phase multiplication and division comparisons. -/
def literalFibrePairNativeStockChart
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    Diffeomorph IA IR (S j) X ∞ := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  let d := A.literalFibrePairNativeActionDiffeomorph hMul hI hAct
  let k := A.literalFibrePairStockActionDiffeomorph j hMul hI
  let f (z : S j) : Z := ((d.symm z.val).1,⟨(d.symm z.val).2,z.property⟩)
  let g := A.literalFibrePairStockFromAction j
  have hf₀ : ContMDiff IA IA ∞ (fun z : S j => d.symm z.val) :=
    d.symm.contMDiff.comp contMDiff_subtype_val
  have hf' : ContMDiff IA IP ∞ (fun z : S j => d.symm z.val) := by
    simpa only [modelWithCornersSelf_prod] using hf₀
  have hf₁ : ContMDiff IA IV ∞ (fun z : S j => (d.symm z.val).1) := contMDiff_fst.comp hf'
  have hfV : ContMDiff IA IE ∞ (fun z : S j => (d.symm z.val).2) := contMDiff_snd.comp hf'
  have hf₂ : ContMDiff IA IE ∞ (fun z : S j => (f z).2) :=
    (ContMDiff.subtypeVal_comp_iff (W j.val) (fun z : S j => (f z).2)).mp hfV
  have hf : ContMDiff IA IP ∞ f := hf₁.prodMk hf₂
  have hd' : ContMDiff IP IA ∞ d := by
    simpa only [modelWithCornersSelf_prod] using d.contMDiff
  let w (v : Z) : G×U := (v.1,v.2.val)
  have hw : ContMDiff IP IP ∞ w :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have hg : ContMDiff IP IA ∞ g := (ContMDiff.subtypeVal_comp_iff (S j) g).mp (hd'.comp hw)
  have he : (fun z : S j => Cj z) = (fun z : S j => k (f z)) := by
    funext z
    have hgf : g (f z) = z := Subtype.ext (d.apply_symm_apply z.val)
    exact (congrArg (fun z' : S j => Cj z') hgf.symm).trans
      (A.literal_fibre_pair_stock_action_forward_exact j hMul hI (f z))
  have he' : (fun p : X => (Cj).symm p) = (fun p : X => g (k.symm p)) :=
    funext (fun p => (A.literal_fibre_pair_stock_action_inverse_exact j hMul hI p).1.symm)
  refine ⟨(Cj).toEquiv,?_,?_⟩
  · exact Eq.mpr (congrArg (fun f' : S j → X => ContMDiff IA IR ∞ f') he) (k.contMDiff.comp hf)
  · exact Eq.mpr (congrArg (fun f' : X → S j => ContMDiff IR IA ∞ f') he') (hg.comp k.symm.contMDiff)

theorem literal_fibre_pair_native_stock_chart_exact
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) (p : X) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    let e := A.literalFibrePairNativeStockChart j hMul hI hAct
    e z = Cj z ∧ e.symm p = (Cj).symm p :=
  ⟨rfl,rfl⟩

/-- The joint original division is native C∞ on the one
actual induced pair manifold, not only along given paths. -/
theorem literal_fibre_pair_native_division
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ContMDiff IA IV ∞ A.literalFibreDivision := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  let d := A.literalFibrePairNativeActionDiffeomorph hMul hI hAct
  have h : ContMDiff IA IP ∞ d.symm := by
    simpa only [modelWithCornersSelf_prod] using d.symm.contMDiff
  exact contMDiff_fst.comp h

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
