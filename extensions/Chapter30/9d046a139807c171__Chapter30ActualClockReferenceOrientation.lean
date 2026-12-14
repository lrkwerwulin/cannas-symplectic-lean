import CannasHarness.Chapter30ActualLiouvilleOrientedReweight
import CannasHarness.Chapter30ActualNativeBasicFixedClock

/-! Orientation of the actual reduced form family on a single native
clock cylinder. Pointwise evaluation of the moving slice is proved
continuous using a single true product chart and its exact horizontal
jet. Nonvanishing on the whole connected clock prevents sign change. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30NativeChern Ch30ActualBasicBand Ch30ActualTopWedge

section Slices
variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ,E) ∞ Q]
local notation "IQ" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,E×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => Q×Clock(r)

theorem actual_native_clock_slice_eval_continuous {r : ℝ} {k : ℕ}
    (Γ : Form (E×ℝ) (Band(r)) k) (hΓ : Γ.IsSmooth) (q : Q) (v : Fin k→E) :
    Continuous (fun t : Clock(r) => Form.pullback (E:=E) (actualNativeClockSection t) Γ q v) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let p : Band(r) := (q,t₀)
  let c := chartAt E q
  let d := chartAt ℝ t₀
  let e := chartAt (E×ℝ) p
  let A := fun t : Clock(r) => (q,t)
  let u := e ∘ A
  have hP : p∈e.source := mem_chart_source _ _
  have hQ : q∈c.source := mem_chart_source _ _
  have hcnt : Continuous A := continuous_const.prodMk continuous_id
  have hT : ContinuousAt u t₀ :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hP)).comp hcnt.continuousAt
  let D : E→L[ℝ](E×ℝ) := (mfderiv IQ IQ c q).prod 0
  let g := fun y => Form.inChart Γ p y (D ∘ v)
  have hg : ContinuousOn g e.target :=
    (continuous_eval_const (D ∘ v)).comp_continuousOn (hΓ p).continuousOn
  have hga : ContinuousAt g (u t₀) := hg.continuousAt (e.open_target.mem_nhds (e.map_source hP))
  have hgu : ContinuousAt (g ∘ u) t₀ := hga.comp hT
  apply hgu.congr
  filter_upwards [hcnt.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hP)] with t ht
  let j := actualNativeClockSection (P:=Q) t
  let m : Q→E×ℝ := fun x => (c x,d t)
  have hmEq : m=e ∘ j := rfl
  have hj : ContMDiff IQ IC ∞ j := actual_native_clock_section_smooth t
  have hn0 : (∞ : ℕ∞ω)≠0 := by simp
  have he : ContMDiffAt IC IC ∞ e (j q) :=
    (contMDiffOn_chart (I:=IC)).contMDiffAt (e.open_source.mem_nhds ht)
  have hm : MDifferentiableAt IQ IC m q := by
    rw [hmEq]
    exact (he.mdifferentiableAt hn0).comp q (hj.mdifferentiableAt hn0)
  have hmc : (mfderiv IQ IC m q : E→L[ℝ](E×ℝ))=D := by
    have hc : MDifferentiableAt IQ IQ c q :=
      ((contMDiffOn_chart (I:=IQ)).contMDiffAt
        (c.open_source.mem_nhds hQ)).mdifferentiableAt hn0
    let k₀ : E→E×ℝ := fun z => (z,d t)
    have hk : HasFDerivAt k₀ ((ContinuousLinearMap.id ℝ E).prod 0) (c q) :=
      (hasFDerivAt_id (c q)).prodMk (hasFDerivAt_const (d t) (c q))
    have hkM : MDifferentiableAt IQ IC k₀ (c q) := hk.differentiableAt.mdifferentiableAt
    have heq := mfderiv_comp q hkM hc
    change (show E→L[ℝ](E×ℝ) from mfderiv IQ IC m q) =
      (mfderiv IQ IC k₀ (c q)).comp (mfderiv IQ IQ c q) at heq
    rw [mfderiv_eq_fderiv,hk.fderiv] at heq
    exact heq.trans (by ext z; rfl)
  have hNear : e.symm ∘ m =ᶠ[𝓝 q] j := by
    filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds ht)] with x hx
    change e.symm (m x)=j x
    rw [hmEq]
    exact e.left_inv hx
  have hinv : MDifferentiableAt IC IC e.symm (m q) :=
    ((contMDiffOn_chart_symm (I:=IC)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source ht))).mdifferentiableAt hn0
  have hjet := hNear.mfderiv_eq (I:=IQ) (I':=IC)
  rw [mfderiv_comp q hinv hm,hmc] at hjet
  change Γ (e.symm (m q)) (mfderiv IC IC e.symm (m q) ∘ (D ∘ v))=
    Γ (j q) (mfderiv IQ IC j q ∘ v)
  have hpEq : e.symm (m q)=j q := e.left_inv ht
  rw [←hjet]
  exact congrArg (fun x : Band(r) => Γ x
    (mfderiv IC IC e.symm (m q) ∘ (D ∘ v))) hpEq
end Slices

section Orientation
variable {n : ℕ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace (RealCoordinates (2*n)) Q]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ Q]
local notation "ES" => RealCoordinates (2*n)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => Q×Clock(r)
local notation "volF" => actualOriginalSmoothSymplecticVolume
local notation "Rat" => actualOrientedTopRatio

theorem actual_clock_native_volume_ratio_positive {r : ℝ} (hr : 0<r)
    (w : SymplecticForm ES Q) (Γ : Form (ES×ℝ) (Band(r)) 2) (hΓ : Γ.IsSmooth)
    (β : Form ES Q 2) (W : Clock(r)→SymplecticForm ES Q)
    (hW : ∀ t, (W t).form =
      Form.pullback (E:=ES) (actualNativeClockSection t) Γ-t.val • β)
    (h0 : (W (bookNativeBandZero r hr)).form=w.form) :
    ∀ t q,0<Rat w (volF (W t)) q := by
  intro t q
  let B := actualLiouvilleOrderedBasis n
  let b : (Fin n×Bool)→ES := B ∘ actualPairedChartOrder n
  let s : Clock(r)→ℝ := fun t => volF (W t) q B
  let a : Clock(r)→ℝ := fun t => Rat w (volF (W t)) q
  let C : ℝ := (((2:ℝ)^(Fintype.card (Fin n))) *
    (Nat.factorial (Fintype.card (Fin n)) : ℝ))⁻¹
  have hForm (v : Fin 2→ES) : Continuous (fun u : Clock(r) => (W u).form q v) := by
    have h : (fun u : Clock(r) => (W u).form q v)=fun u =>
        (Form.pullback (E:=ES) (actualNativeClockSection u) Γ) q v-u.val * β q v := by
      funext u
      rw [hW]
      rfl
    rw [h]
    exact (actual_native_clock_slice_eval_continuous Γ hΓ q v).sub
      (continuous_subtype_val.mul continuous_const)
  have hP (t : Clock(r)) :
      s t=C * ∑ σ : Equiv.Perm (Fin n×Bool), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n,(W t).form q ![b (σ (i,false)),b (σ (i,true))] := by
    change (volF (W t) q).toAlternatingMap B=_
    rw [actual_original_symplectic_volume_exact_intrinsic]
    change actualNormalizedPairedTopWedge
      (actualAlternatingTwoBilin ((W t).form q).toAlternatingMap) b=_
    rw [actual_normalized_paired_top_wedge_sum]
    simp only [C,actual_alternating_two_bilin_apply,Units.smul_def,zsmul_eq_mul]
    rfl
  have hs : Continuous s := by
    rw [funext hP]
    apply continuous_const.mul
    refine continuous_finsetSum _ (fun σ _=>continuous_const.mul ?_)
    exact continuous_finsetProd _ (fun i _=>hForm _)
  have ha : Continuous a := hs.div_const _
  have hne (u : Clock(r)) : a u≠0 :=
    actual_oriented_symplectic_volume_ratio_ne_zero w (W u) q
  have hEq (F G : SymplecticForm ES Q) (h : F.form=G.form) : F=G := by
    cases F
    cases G
    congr
  have h0' : W (bookNativeBandZero r hr)=w := hEq _ _ h0
  have h1 : a (bookNativeBandZero r hr)=1 := by
    change Rat w (volF (W (bookNativeBandZero r hr))) q=1
    rw [h0',actual_oriented_top_ratio_reference]
  letI : PreconnectedSpace (Clock(r)) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioo (a:=-r) (b:=r))
  have hrange := isPreconnected_range ha
  by_contra hnot
  have hz : 0∈range a :=
    hrange.Icc_subset ⟨t,rfl⟩ ⟨bookNativeBandZero r hr,rfl⟩
      ⟨le_of_not_gt hnot,by rw [h1]; norm_num⟩
  obtain ⟨u,hu⟩ := hz
  exact hne u hu
end Orientation

#print axioms actual_native_clock_slice_eval_continuous
#print axioms actual_clock_native_volume_ratio_positive
end CannasHarness.Smooth.Ch30NativeVolume
