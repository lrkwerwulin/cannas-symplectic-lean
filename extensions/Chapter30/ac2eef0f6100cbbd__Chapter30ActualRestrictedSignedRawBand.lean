import CannasHarness.Chapter30ActualMoserCoreTransport

/-! The same literal ambient transverse product restricted to the
same narrower open moment band, with actual inverse and
clock. The signed model also restricts by precisely the same
inclusion, without changing the reference connection or the sign. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch30FiniteCoverVolume
open Ch27NativePullback Ch16LocalExteriorCalculus
variable {F E H P M Q : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Q] [ChartedSpace H Q]
local notation "VM" => (F×ℝ)
local notation "IP" => 𝓘(ℝ,F)
local notation "IJ" => 𝓘(ℝ,VM)
local notation "IM" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation:max "Clock(" a ")" => BookNativeMomentClock a
local notation:max "Band(" a ")" => P×Clock(a)
variable {ν : M→ℝ} {hν : Continuous ν} {i : P→M} {r a : ℝ}
local notation:max "Ambient(" a ")" => bookNativeActualMomentBand ν hν a
local notation:max "Raw(" a ")" => BookNativeRawMomentBand (E:=E) (F:=F) ν hν a i

omit [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Q] [ChartedSpace H Q] in
/-- Restrict the existing actual tube to a literal narrower
ambient band using the exact clock. The inverse uses its actual
inverse tube at the original physical points. -/
def actualNativeRestrictRawMomentBand (U : Raw(r)) (ha : 0<a) (h : a≤r) : Raw(a) := by
  let J : Band(a)→Band(r) := actualNativeNarrowBandIncl h
  let j (x : Ambient(a)) : Ambient(r) :=
    ⟨x.val,⟨(neg_le_neg h).trans_lt x.property.1,x.property.2.trans_le h⟩⟩
  let q (x : Ambient(a)) := U.tube.symm (j x)
  have hq (x : Ambient(a)) : ν x.val=(q x).2.val := by
    have hu := U.clock (q x)
    rw [show U.tube (q x)=j x from U.tube.apply_symm_apply _] at hu
    exact hu
  let f (p : Band(a)) : Ambient(a) :=
    ⟨U.map (J p),by
      change ν (U.tube (J p):M)∈Ioo (-a) a
      rw [U.clock (J p)]
      exact p.2.property⟩
  let s (x : Ambient(a)) : Clock(a) := ⟨(q x).2.val,by rw [←hq]; exact x.property⟩
  let k (x : Ambient(a)) : Band(a) := ((q x).1,s x)
  have hJ : ContMDiff IJ IJ ∞ J := actual_native_narrow_band_incl_smooth (F:=F) h
  have hj : ContMDiff IM IM ∞ j :=
    (ContMDiff.subtypeVal_comp_iff (Ambient(r)) j).mp contMDiff_subtype_val
  have hf : ContMDiff IJ IM ∞ f :=
    (ContMDiff.subtypeVal_comp_iff (Ambient(a)) f).mp (U.map_smooth.comp hJ)
  have hqS : ContMDiff IM IJ ∞ q := U.tube.symm.contMDiff.comp hj
  have hs : ContMDiff IM IR ∞ s :=
    (ContMDiff.subtypeVal_comp_iff (Clock(a)) s).mp
      ((actual_native_stock_clock_time_smooth (F:=F) (P:=P) r).comp hqS)
  have hk₁ : ContMDiff IM IP ∞ (fun x : Ambient(a)=>(q x).1) :=
    (actual_native_stock_clock_first_smooth (F:=F) (P:=P) r).comp hqS
  have hk : ContMDiff IM IJ ∞ k := by
    rw [modelWithCornersSelf_prod (E:=F) (F:=ℝ)]
    exact hk₁.prodMk hs
  have hQ (x : Ambient(a)) : J (k x)=q x := Prod.ext rfl (Subtype.ext rfl)
  have hF (p : Band(a)) : j (f p)=U.tube (J p) := Subtype.ext rfl
  refine ⟨ha,⟨⟨f,k,?_,?_⟩,hf,hk⟩,?_,?_⟩
  · intro x
    have he : J (k (f x))=J x := by
      rw [hQ]
      change U.tube.symm (j (f x))=J x
      rw [hF,U.tube.symm_apply_apply]
    exact Prod.ext (congrArg (Prod.fst:Band(r)→P) he) (Subtype.ext (congrArg (fun y : Band(r)=>y.2.val) he))
  · intro x
    apply Subtype.ext
    change U.map (J (k x))=x.val
    rw [hQ]
    exact congrArg Subtype.val (U.tube.apply_symm_apply (j x))
  · intro p
    exact U.clock (J p)
  · intro p
    change U.map (J (p,bookNativeBandZero a ha))=i p
    rw [show J (p,bookNativeBandZero a ha)=(p,bookNativeBandZero r U.positive) from
      Prod.ext rfl (Subtype.ext rfl)]
    exact U.zero p

omit [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Q] [ChartedSpace H Q] in
theorem actual_native_restricted_raw_band_map (U : Raw(r)) (ha : 0<a) (h : a≤r) :
    (actualNativeRestrictRawMomentBand U ha h).map=U.map ∘ actualNativeNarrowBandIncl h := rfl

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] in
theorem actual_native_signed_model_narrow_pullback
    (h : a≤r) (π : P→Q) (hπ : ContMDiff IP IQ ∞ π)
    (W : Form H Q 2) (α : Form F P 1) (hα : α.IsSmooth) :
    Form.pullback (E:=VM) (actualNativeNarrowBandIncl h) (actualNativeSignedClockModel r π W α)=
      actualNativeSignedClockModel a π W α := by
  let J : Band(a)→Band(r) := actualNativeNarrowBandIncl h
  have hJ : ContMDiff IJ IJ ∞ J := actual_native_narrow_band_incl_smooth (F:=F) h
  let A (c : ℝ) := actualNativeBandClockWeightedConnection c α
  have hA : (A r).IsSmooth :=
    actual_native_coupling_scaled_one_smooth _ (actual_native_stock_clock_time_smooth r) _
      (native_pullback_smooth Prod.fst (actual_native_stock_clock_first_smooth r) α hα)
  have hC : Form.pullback (E:=VM) J (actualNativeBandReferenceConnection r α)=
      actualNativeBandReferenceConnection a α :=
    (actual_native_cover_form_pullback_comp J (Prod.fst:Band(r)→P) hJ
      (actual_native_stock_clock_first_smooth r) α).symm
  have hP : Form.pullback (E:=VM) J (A r)=A a := by
    funext x
    rw [actual_native_narrow_band_pullback_at h]
    have e := congrFun hC x
    rw [actual_native_narrow_band_pullback_at h] at e
    exact congrArg (fun v : VM [⋀^Fin 1]→L[ℝ]ℝ=>x.2.val • v) e
  have hD : Form.pullback (E:=VM) J (Form.exteriorDerivative (A r))=
      Form.exteriorDerivative (A a) := by
    rw [←hP]
    funext x
    exact (exteriorDerivative_pullback_onOpen J isOpen_univ hJ.contMDiffOn _ hA x (mem_univ _)).symm
  have hW : Form.pullback (E:=VM) J (Form.pullback (E:=VM) (fun x : Band(r)=>π x.1) W)=
      Form.pullback (E:=VM) (fun x : Band(a)=>π x.1) W :=
    (actual_native_cover_form_pullback_comp J (fun x : Band(r)=>π x.1) hJ
      (hπ.comp (actual_native_stock_clock_first_smooth r)) W).symm
  change Form.pullback (E:=VM) J (Form.pullback (E:=VM) (fun x : Band(r)=>π x.1) W-
    Form.exteriorDerivative (A r))=Form.pullback (E:=VM) (fun x : Band(a)=>π x.1) W-
      Form.exteriorDerivative (A a)
  rw [actual_native_signed_model_pullback_sub,hW,hD]

#print axioms actualNativeRestrictRawMomentBand
#print axioms actual_native_restricted_raw_band_map
#print axioms actual_native_signed_model_narrow_pullback
end CannasHarness.Smooth.Ch30ActualFullSignedBand
