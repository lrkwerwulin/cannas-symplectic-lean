import CannasHarness.Chapter30ActualBandLiteralStockEquivariance

/-! Actual stock coordinate changes on the whole same-anchor
band are the true fixed-section right multipliers. The action
of the original group itself remains on the left. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualNativeFiniteAnchoredPhaseCover
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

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
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IPH" => (ModelWithCorners.prod (ModelWithCorners.prod IV IH) IY)
local notation "IP" => (ModelWithCorners.prod IQ IV)
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "D" => (BookActualBandLiteralFibre (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "T" => (BookActualBandFibreTagTotal (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "τT" => (bookActualBandFibreTagTopology (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "H₁" => (bookActualBandFibreTagHomeo (hInv:=hInv) (c:=c) (r:=r) hμ)

local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
variable (i j : ↥A.centers)
local notation "S" => (B.sectionAt i.val)
local notation "R" => (B.sectionAt j.val)

/-- Actual common base of the two selected stock charts in
the single original band quotient. -/
def literalStockJointOverlap : Opens Q_U :=
  O i.val ⊓ O j.val

local notation "Q" => (A.literalStockJointOverlap i j)
local notation "Qf" => (BookActualCenteredOrbitSection.overlapBase S R)

/-- Read the actual overlap point in the one original anchor
quotient. No clock is included in the fixed gauge's input. -/
def literalStockOverlapAnchor (q : Q) : Qf :=
  ⟨((ρa) q.val).1,⟨(book_actual_anchored_phase_base_iff P a S q.val).mp q.property.1,
    (book_actual_anchored_phase_base_iff P a R q.val).mp q.property.2⟩⟩

/-- Original fixed-section phase on the precise anchored
readout of the actual joint overlap. -/
def literalStockOverlapGauge (q : Q) : G :=
  (S).overlapGauge (R) B.free (A.literalStockOverlapAnchor i j q)

local notation "γ" => (A.literalStockOverlapGauge i j)

theorem literal_stock_overlap_gauge_smooth : ContMDiff IQ IV ∞ γ := by
  let f := A.literalStockOverlapAnchor i j
  let k : Q → O i.val := Opens.inclusion inf_le_left
  have hk : ContMDiff IQ IQ ∞ k := contMDiff_inclusion inf_le_left
  have hq : ContMDiff IQ IHC ∞ (fun q : Q => (A.chart i).orbit (k q)) :=
    (A.chart i).orbit.contMDiff.comp hk
  have he : (fun q : Q => ((A.chart i).orbit (k q)).1.val) = fun q : Q => (f q).val :=
    funext (fun q => congrArg (Prod.fst : Qa×C → Qa) ((A.chart i).baseExact (k q)))
  have hraw : ContMDiff IQ IH ∞ (fun q : Q => ((A.chart i).orbit (k q)).1.val) :=
    contMDiff_subtype_val.comp (contMDiff_fst.comp hq)
  have hf : ContMDiff IQ IH ∞ f := (ContMDiff.subtypeVal_comp_iff Qf f).mp
    (Eq.mp (congrArg (fun v : Q → Qa => ContMDiff IQ IH ∞ v) he) hraw)
  exact ((S).overlap_gauge_smooth (R) B.free (B.smoothPhase j.val)).comp hf

/-- A true fixed overlap point determines an original orbit
class at any actual clock via the very same band readout. -/
def literalStockOverlapLift (q : Qf) (t : C) : Q := by
  let z := (ρa).symm (q.val,t)
  have h : ((ρa) z).1 = q.val :=
    congrArg (Prod.fst : Qa×C → Qa) ((ρa).apply_symm_apply (q.val,t))
  refine ⟨z,?_⟩
  exact ⟨(book_actual_anchored_phase_base_iff P a S z).mpr
      ((congrArg (fun b : Qa => b∈(S).base) h).mpr q.property.1),
    (book_actual_anchored_phase_base_iff P a R z).mpr
      ((congrArg (fun b : Qa => b∈(R).base) h).mpr q.property.2)⟩

theorem literal_stock_overlap_gauge_at_clock (q : Qf) (t : C) :
    γ (A.literalStockOverlapLift i j q t) = (S).overlapGauge (R) B.free q := by
  have h : A.literalStockOverlapAnchor i j (A.literalStockOverlapLift i j q t) = q :=
    Subtype.ext (congrArg (Prod.fst : Qa×C → Qa) ((ρa).apply_symm_apply (q.val,t)))
  exact congrArg ((S).overlapGauge (R) B.free) h

/-- Original physical stock inverse formulas agree as points,
using the tested right translation of the old fixed phases. -/
theorem literal_stock_overlap_inverse_same_rep (q : Q) (g : G) :
    (A.stockAt i).toOpenPartialHomeomorph.symm (q.val,g) =
      (A.stockAt j).toOpenPartialHomeomorph.symm (q.val,g*γ q) := by
  let qi : O i.val := ⟨q.val,q.property.1⟩
  let qj : O j.val := ⟨q.val,q.property.2⟩
  let u := (A.chart i).orbit qi
  let v := (A.chart j).orbit qj
  let z := A.literalStockOverlapAnchor i j q
  have hu := (A.chart i).baseExact qi
  have hv := (A.chart j).baseExact qj
  have hi : u.1 = Opens.inclusion inf_le_left z :=
    Subtype.ext (congrArg (Prod.fst : Qa×C → Qa) hu)
  have hj : v.1 = Opens.inclusion inf_le_right z :=
    Subtype.ext (congrArg (Prod.fst : Qa×C → Qa) hv)
  have ht : u.2 = v.2 := (congrArg (Prod.snd : Qa×C → C) hu).trans
    (congrArg (Prod.snd : Qa×C → C) hv).symm
  have hGauge : γ q • (R).lift v.1 = (S).lift u.1 := by
    rw [hi,hj]
    exact (S).overlap_gauge_spec (R) B.free z
  have hRep : (g • (S).lift u.1,u.2) = ((g*γ q) • (R).lift v.1,v.2) :=
    Prod.ext ((congrArg (g • ·) hGauge).symm.trans (mul_smul g (γ q) ((R).lift v.1)).symm) ht
  exact ((A.chart i).stock_trivialization_inverse qi g).trans
    (((A.chart i).writeExact ((g,u.1),u.2)).trans ((congrArg (ra).symm hRep).trans
      (((A.chart j).writeExact ((g*γ q,v.1),v.2)).symm.trans
        ((A.chart j).stock_trivialization_inverse qj (g*γ q)).symm)))

/-- On the exact true overlap, the tagged stock transition is
right multiplication by the actual anchor gauge. This is the
transition for two positive left-action local trivializations. -/
theorem tagged_stock_overlap_coord_change (q : Q) (g : G) :
    letI := τT
    (A.taggedStockAt i).coordChange (A.taggedStockAt j) q.val g = g*γ q := by
  letI := τT
  let ei := A.taggedStockAt i
  let ej := A.taggedStockAt j
  have hi := (A.tagged_stock_exact i).2.2.2.2 (q.val,g)
  have hj := (A.tagged_stock_exact j).2.2.2.2 (q.val,g*γ q)
  have hp := A.literal_stock_overlap_inverse_same_rep i j q g
  have he : ei.toOpenPartialHomeomorph.symm (q.val,g) = ej.toOpenPartialHomeomorph.symm (q.val,g*γ q) :=
    (H₁).injective (hi.trans (hp.trans hj.symm))
  have hb : q.val∈ej.baseSet := q.property.2
  have hc : ej (ej.toOpenPartialHomeomorph.symm (q.val,g*γ q)) = (q.val,g*γ q) :=
    ej.apply_symm_apply' hb
  exact congrArg (Prod.snd : Q_U×G → G) ((congrArg (fun z : T => ej z) he).trans hc)

theorem tagged_stock_overlap_reverse_multiplier (q : Q) :
    γ q * A.literalStockOverlapGauge j i
      (⟨q.val,⟨q.property.2,q.property.1⟩⟩ : A.literalStockJointOverlap j i) = 1 := by
  letI := τT
  let ei := A.taggedStockAt i
  let ej := A.taggedStockAt j
  let v : A.literalStockJointOverlap j i := ⟨q.val,⟨q.property.2,q.property.1⟩⟩
  have hi : q.val∈ei.baseSet := q.property.1
  have hj : q.val∈ej.baseSet := q.property.2
  calc
    γ q * A.literalStockOverlapGauge j i v =
        (1*γ q) * A.literalStockOverlapGauge j i v := by rw [one_mul]
    _ = ej.coordChange ei q.val (1*γ q) :=
      (A.tagged_stock_overlap_coord_change j i v _).symm
    _ = ej.coordChange ei q.val (ei.coordChange ej q.val 1) :=
      congrArg (ej.coordChange ei q.val) (A.tagged_stock_overlap_coord_change i j q 1).symm
    _ = ei.coordChange ei q.val 1 := ei.coordChange_coordChange ej ei hi hj 1
    _ = 1 := ei.coordChange_same_apply hi 1

end Cannas.ActualBookNearbyFree.BookActualNativeFiniteAnchoredPhaseCover
