import CannasHarness.Chapter30ActualNativeStockBasicCurvature
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Maps.Proper.Basic

/-! The literal native open regular band and its actual
fixed-clock level embeddings. Input is the geometric tube
from 30.6, not a reduction, class or comparison assertion.
The open-subtype derivative argument is adapted narrowly from
the archived Chapter30ActualMomentTubeDifferential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

abbrev BookNativeMomentClock (c : ℝ) : Opens ℝ := ⟨Ioo (-c) c,isOpen_Ioo⟩

abbrev bookNativeActualMomentBand {M : Type*} [TopologicalSpace M]
    (μ : M→ℝ) (hμ : Continuous μ) (c : ℝ) : Opens M :=
  ⟨μ ⁻¹' Ioo (-c) c,(isOpen_Ioo.preimage hμ)⟩

variable {E F M Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IJ" => ModelWithCorners.prod IF IR

instance (priority:=10) bookNativeBandProductChartedSpace (c : ℝ) :
    ChartedSpace (F×ℝ) (Z×BookNativeMomentClock c) :=
  prodChartedSpace F Z ℝ (BookNativeMomentClock c)

instance (c : ℝ) [IsManifold 𝓘(ℝ,F) ∞ Z] : IsManifold 𝓘(ℝ,F×ℝ) ∞ (Z×BookNativeMomentClock c) := by
  have h : IsManifold IJ ∞ (Z×BookNativeMomentClock c) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

def bookNativeBandZero (c : ℝ) (hc : 0<c) : BookNativeMomentClock c :=
  ⟨0,⟨neg_lt_zero.mpr hc,hc⟩⟩

structure BookNativeRawMomentBand (μ : M→ℝ) (hμ : Continuous μ) (c : ℝ) (i : Z→M) where
  positive : 0<c
  tube : Diffeomorph IH IE (Z×BookNativeMomentClock c) (bookNativeActualMomentBand μ hμ c) ∞
  clock : ∀ p,μ (tube p : M)=(p.2:ℝ)
  zero : ∀ z,(tube (z,bookNativeBandZero c positive):M)=i z

variable {μ : M→ℝ} {hμ : Continuous μ} {c : ℝ} {i : Z→M}
local notation "N" => Z×BookNativeMomentClock c
local notation "Band" => BookNativeRawMomentBand (E:=E) (F:=F) μ hμ c i

def BookNativeRawMomentBand.map (d : Band) : N→M :=
  fun p => (d.tube p:M)

def BookNativeRawMomentBand.slice (d : Band) (t : BookNativeMomentClock c) : Z→M :=
  fun z => d.map (z,t)

/-- The literal embedded ambient chart derivative of the open
inclusion, using its actual inherited chart. -/
private theorem book_native_open_subtype_derivative (U : Opens M) (p : U) :
    (show E→L[ℝ]E from mfderiv IE IE (Subtype.val : U→M) p)=ContinuousLinearMap.id ℝ E := by
  let a := chartAt E p.val
  let b := chartAt E p
  have hmd : MDifferentiableAt IE IE (Subtype.val : U→M) p :=
    (contMDiff_subtype_val (I:=IE) (U:=U) (n:=∞)).mdifferentiableAt (by simp)
  have hT : a p.val∈a.target := a.map_source (mem_chart_source E p.val)
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H:=E) (x:=p)
  have hEq : writtenInExtChartAt IE IE p (Subtype.val : U→M) =ᶠ[𝓝 (a p.val)] id := by
    filter_upwards [h,a.open_target.mem_nhds hT] with y hy hy'
    change a ((b.symm y).val)=y
    exact (congrArg a hy.symm).trans (a.right_inv hy')
  have hC : (extChartAt IE p) p=a p.val := rfl
  have hR : range (IE : E→E)=univ := by simp
  simp only [mfderiv,hmd,if_pos,hR,fderivWithin_univ,hC]
  change fderiv ℝ (writtenInExtChartAt IE IE p (Subtype.val : U→M)) (a p.val)=_
  rw [hEq.fderiv_eq,fderiv_id]

theorem BookNativeRawMomentBand.map_smooth (d : Band) :
    ContMDiff IH IE ∞ d.map :=
  contMDiff_subtype_val.comp d.tube.contMDiff

theorem BookNativeRawMomentBand.slice_smooth (d : Band) (t : BookNativeMomentClock c) :
    ContMDiff IF IE ∞ (d.slice t) := by
  have hProd : ContMDiff IF IH ∞ (fun z : Z => (z,t)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  exact d.map_smooth.comp hProd

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem BookNativeRawMomentBand.map_derivative_bijective (d : Band) (p : N) :
    Function.Bijective (show (F×ℝ)→L[ℝ]E from mfderiv IH IE d.map p) := by
  let T := bookNativeActualMomentBand μ hμ c
  let J : (F×ℝ)→L[ℝ]E := mfderiv IH IE d.tube p
  have hJ := (d.tube.mfderivToContinuousLinearEquiv (by simp) p).bijective
  have hD := mfderiv_comp p
    ((contMDiff_subtype_val (I:=IE) (U:=T) (n:=∞)).mdifferentiableAt (by simp) (x:=d.tube p))
    (d.tube.contMDiff.mdifferentiableAt (by simp))
  change (show (F×ℝ)→L[ℝ]E from mfderiv IH IE d.map p)=
    (show E→L[ℝ]E from mfderiv IE IE (Subtype.val:T→M) (d.tube p)).comp J at hD
  rw [book_native_open_subtype_derivative,ContinuousLinearMap.id_comp] at hD
  exact (congrArg (fun C : (F×ℝ)→L[ℝ]E => Function.Bijective C) hD).mpr hJ

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem BookNativeRawMomentBand.slice_derivative (d : Band) (t : BookNativeMomentClock c)
    (z : Z) (v : F) :
    (show F→L[ℝ]E from mfderiv IF IE (d.slice t) z) v=
      (show (F×ℝ)→L[ℝ]E from mfderiv IH IE d.map (z,t)) (v,0) := by
  let s : Z→N := fun z => (z,t)
  have hd : MDifferentiableAt IF IH s z := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hD := mfderiv_comp z (d.map_smooth.mdifferentiableAt (by simp) (x:=s z)) hd
  have hS : (show F→L[ℝ](F×ℝ) from mfderiv IF IH s z) v=(v,0) := by
    rw [modelWithCornersSelf_prod]
    change (show F→L[ℝ](F×ℝ) from
      mfderiv IF IJ (fun z : Z => ((id : Z→Z) z,t)) z) v=_
    rw [mfderiv_prodMk mdifferentiableAt_id (mdifferentiableAt_const (c:=t)),mfderiv_id,mfderiv_const]
    rfl
  exact (DFunLike.congr_fun hD v).trans
    (congrArg (fun u : F×ℝ => (show (F×ℝ)→L[ℝ]E from mfderiv IH IE d.map (z,t)) u) hS)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem BookNativeRawMomentBand.slice_range (d : Band) (t : BookNativeMomentClock c) :
    range (d.slice t)=μ ⁻¹' {(t:ℝ)} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact d.clock (z,t)
  · intro hp
    let q : bookNativeActualMomentBand μ hμ c :=
      ⟨p,by change μ p∈Ioo (-c) c; rw [show μ p=(t:ℝ) from hp]; exact t.2⟩
    let a := d.tube.symm q
    have ha : d.map a=p := congrArg Subtype.val (d.tube.apply_symm_apply q)
    have ha₂ : a.2=t := by
      apply Subtype.ext
      rw [←d.clock a]
      change μ (d.map a)=(t:ℝ)
      rw [ha]
      exact hp
    refine ⟨a.1,?_⟩
    change d.map (a.1,t)=p
    rw [←ha₂]
    exact ha

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z] in
/-- Every physical level in the true band is regular, by
differentiating the genuine curve along its open clock. -/
theorem BookNativeRawMomentBand.level_regular (d : Band)
    (hs : ContMDiff IE IR ∞ μ) (t : BookNativeMomentClock c)
    (p : M) (hp : p∈μ ⁻¹' {(t:ℝ)}) :
    Surjective (show E→L[ℝ]ℝ from mfderiv IE IR μ p) := by
  have ha : p∈range (d.slice t) := by rw [d.slice_range t]; exact hp
  obtain ⟨z,rfl⟩ := ha
  let f : BookNativeMomentClock c→M := fun r => d.map (z,r)
  have hF : ContMDiff IR IH ∞ (fun r : BookNativeMomentClock c => (z,r)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hf : ContMDiff IR IE ∞ f := d.map_smooth.comp hF
  have he : μ∘f=(Subtype.val : BookNativeMomentClock c→ℝ) := funext fun r => d.clock (z,r)
  have hd := mfderiv_comp t (hs.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  let Fd : ℝ→L[ℝ]E := mfderiv IR IE f t
  let Ud : E→L[ℝ]ℝ := mfderiv IE IR μ (f t)
  have hD' : (show ℝ→L[ℝ]ℝ from mfderiv IR IR (μ∘f) t)=Ud.comp Fd := hd
  have hL : (show ℝ→L[ℝ]ℝ from mfderiv IR IR (μ∘f) t)=ContinuousLinearMap.id ℝ ℝ :=
    (congrArg (fun q : BookNativeMomentClock c→ℝ =>
      (show ℝ→L[ℝ]ℝ from mfderiv IR IR q t)) he).trans (book_native_open_subtype_derivative _ t)
  intro r
  exact ⟨Fd r,DFunLike.congr_fun (hD'.symm.trans hL) r⟩

theorem BookNativeRawMomentBand.initial_compact (S : ClosedSubmanifold F Z E M)
    (d : BookNativeRawMomentBand (E:=E) (F:=F) μ hμ c S.inclusion) (hProper : IsProperMap μ) :
    CompactSpace Z := by
  have hs : S.inclusion ⁻¹' (μ ⁻¹' {(0:ℝ)})=univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    change μ (S.inclusion z)=0
    rw [←d.zero z]
    exact d.clock (z,bookNativeBandZero c d.positive)
  rw [←isCompact_univ_iff,←hs]
  exact S.closedEmbedding.2.2 _ (hProper.isCompact_preimage isCompact_singleton)

def BookNativeRawMomentBand.levelEmbedding [T2Space M] [CompactSpace Z]
    (d : Band) (t : BookNativeMomentClock c) : ClosedSubmanifold F Z E M where
  inclusion := d.slice t
  closedEmbedding := by
    refine ⟨⟨d.slice_smooth t,?_⟩,?_ ,?_⟩
    · intro z u v huv
      have hv := (d.slice_derivative t z u).symm.trans (huv.trans (d.slice_derivative t z v))
      exact congrArg Prod.fst ((d.map_derivative_bijective (z,t)).injective hv)
    · intro z z' h
      have hh : d.tube (z,t)=d.tube (z',t) := Subtype.ext h
      exact congrArg Prod.fst (d.tube.injective hh)
    · intro T hT
      exact (hT.isClosed.preimage (d.slice_smooth t).continuous).isCompact

#print axioms BookNativeRawMomentBand.map_derivative_bijective
#print axioms BookNativeRawMomentBand.level_regular
#print axioms BookNativeRawMomentBand.slice_derivative
#print axioms BookNativeRawMomentBand.slice_range
#print axioms BookNativeRawMomentBand.initial_compact
#print axioms BookNativeRawMomentBand.levelEmbedding
end CannasHarness.Smooth.Ch30NativeChern
