import CannasHarness.Chapter30ActualBandLiteralPairStockTangentCoordinates

/-! The ambient inclusion is literally Subtype.val from the original
pair atlas. Its coordinate jet is an explicit common-base product of
the two actual physical stock inverse jets at the two actual legs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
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
  {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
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
local notation "X" => (H × BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "IU₂" => (ModelWithCorners.prod IE IE)
local notation "IJ" => (ModelWithCorners.prod IQ IV)
variable (j : ↥A.centers)
local notation "Qj" => (A.chart j)
local notation "Z" => (O j.val × (G×G))
local notation "Yj" => (O j.val × G)
local notation "pick1" => (fun w : Z => ((Prod.fst w,Prod.fst (Prod.snd w)) : Yj))
local notation "pick2" => (fun w : Z => ((Prod.fst w,Prod.snd (Prod.snd w)) : Yj))

local notation "iL" => (Subtype.val : L → U×U)
local notation "writePair" => (A.literalBandPairStockWrite j)
local notation "P₁" => (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ X (V×V))
  (ContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ V V) (ContinuousLinearMap.snd ℝ X (V×V))))
local notation "P₂" => (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ X (V×V))
  (ContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ V V) (ContinuousLinearMap.snd ℝ X (V×V))))

/-- The true mfderiv of the literal ambient inclusion. -/
def literalBandPairInclusionTangent
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : L) : V×E →L[ℝ] E×E := by
  letI : ChartedSpace (V×E) L := A.literalFibrePairInducedAtlas hMul hI hAct
  exact mfderiv IA IU₂ iL z

/-- The true derivative of the pair chart's included inverse. -/
def literalBandPairStockTangentWrite
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) : X×(V×V) →L[ℝ] V×E := by
  letI : ChartedSpace (V×E) L := A.literalFibrePairInducedAtlas hMul hI hAct
  exact mfderiv IR IA writePair (A.literalFibrePairStockCoordinates j z)

/-- The true matching read derivative of the same pair stock chart. -/
def literalBandPairStockTangentRead
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) : V×E →L[ℝ] X×(V×V) := by
  letI : ChartedSpace (V×E) L := A.literalFibrePairInducedAtlas hMul hI hAct
  let d := A.literalFibrePairNativeStockChart j hMul hI hAct
  exact mfderiv IA IR d z

/-- Both inverse jets are taken at their literal matched basepoints.
The open-subtype inclusion in the pair atlas has the identity jet. -/
theorem literal_band_pair_stock_tangent_inverse
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) :
    (A.literalBandPairStockTangentRead j hMul hI hAct z).comp
        (A.literalBandPairStockTangentWrite j hMul hI hAct z) =
      ContinuousLinearMap.id ℝ (X×(V×V)) ∧
    (A.literalBandPairStockTangentWrite j hMul hI hAct z).comp
        (A.literalBandPairStockTangentRead j hMul hI hAct z) =
      ContinuousLinearMap.id ℝ (V×E) := by
  letI : ChartedSpace (V×E) L := A.literalFibrePairInducedAtlas hMul hI hAct
  let f := A.literalFibrePairNativeStockChart j hMul hI hAct
  let b : Z := f z
  let g : Z → S j := f.symm
  have hi : HasMFDerivAt IA IA (Subtype.val : S j → L) (g b)
      (ContinuousLinearMap.id ℝ (V×E)) :=
    book_hasMFDerivAt_native_open_subtype_val (S j) (g b)
  have hg : HasMFDerivAt IR IA g b (mfderiv IR IA g b) :=
    (f.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hm := (hi.comp b hg).mfderiv
  change (A.literalBandPairStockTangentWrite j hMul hI hAct z) =
    (ContinuousLinearMap.id ℝ (V×E)).comp (mfderiv IR IA f.symm (f z)) at hm
  rw [ContinuousLinearMap.id_comp] at hm
  rw [hm]
  obtain ⟨ha,hb⟩ := book_native_mfderiv_two_sided_inverse f z
  exact ⟨hb,ha⟩

/-- In stock coordinates the actual inclusion derivative applies
D(write) on each original leg using the SAME base velocity. -/
theorem literal_band_pair_inclusion_tangent_stock
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) :
    (A.literalBandPairInclusionTangent hMul hI hAct z.val).comp
        (A.literalBandPairStockTangentWrite j hMul hI hAct z) =
      ((A.literalBandStockTangentWrite j (A.literalBandPairStockFirst j z)).comp P₁).prod
        ((A.literalBandStockTangentWrite j (A.literalBandPairStockSecond j z)).comp P₂) := by
  letI : ChartedSpace (V×E) L := A.literalFibrePairInducedAtlas hMul hI hAct
  let b : Z := A.literalFibrePairStockCoordinates j z
  let f : Yj → U := A.literalBandStockWrite j
  let u := A.literalBandPairStockFirst j z
  let v := A.literalBandPairStockSecond j z
  let D₁ : X×V →L[ℝ] E := A.literalBandStockTangentWrite j u
  let D₂ : X×V →L[ℝ] E := A.literalBandStockTangentWrite j v
  have hr := A.literal_band_pair_stock_read_at_legs j z
  have h₁ : (Qj).stockCoordinates u = pick1 b := hr.1
  have h₂ : (Qj).stockCoordinates v = pick2 b := hr.2
  have hfd₁ : HasMFDerivAt IJ IE f ((Qj).stockCoordinates u) D₁ :=
    ((A.literal_band_stock_write_smooth j).mdifferentiableAt (by simp)).hasMFDerivAt
  have hfd₂ : HasMFDerivAt IJ IE f ((Qj).stockCoordinates v) D₂ :=
    ((A.literal_band_stock_write_smooth j).mdifferentiableAt (by simp)).hasMFDerivAt
  have hf₁ : HasMFDerivAt IJ IE f (pick1 b) D₁ :=
    (congrArg (fun w : Yj => HasMFDerivAt IJ IE f w D₁) h₁).mp hfd₁
  have hf₂ : HasMFDerivAt IJ IE f (pick2 b) D₂ :=
    (congrArg (fun w : Yj => HasMFDerivAt IJ IE f w D₂) h₂).mp hfd₂
  let Pj : Z → U×U := fun p => (f (pick1 p),f (pick2 p))
  have hjet : HasMFDerivAt IR IU₂ Pj b ((D₁.comp P₁).prod (D₂.comp P₂)) :=
    (hf₁.comp b (A.literal_band_pair_stock_first_select_jet j b)).prodMk
      (hf₂.comp b (A.literal_band_pair_stock_second_select_jet j b))
  have hi : MDifferentiableAt IA IU₂ iL (writePair b) :=
    (A.literal_fibre_pair_native_inclusion hMul hI hAct).mdifferentiableAt (by simp)
  have hw : MDifferentiableAt IR IA writePair b :=
    (A.literal_band_pair_stock_write_smooth j hMul hI hAct).mdifferentiableAt (by simp)
  have hd := mfderiv_comp (I:=IR) (I':=IA) (I'':=IU₂) (f:=writePair) (g:=iL) b hi hw
  have he : iL ∘ writePair = Pj := funext (A.literal_band_pair_stock_write_legs j)
  have hcen : writePair b = z.val := A.literal_band_pair_stock_write_center j z
  rw [he,hjet.mfderiv,hcen] at hd
  exact hd.symm

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
