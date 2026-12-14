import CannasHarness.Chapter11HoferNativeBishopCommonAngleMeasureBudget
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! An actual positive Stieltjes measure from a strict subsequence of
uniformly bounded angular measures, with original distribution-function
convergence at its continuity points. No assumption of a weak limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function MeasureTheory Metric Topology
open scoped Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferNativeBoundary

private theorem native_measure_cdf_rational_diagonal
    (D : ℕ→ℚ→ℝ) (C : ℝ) (hD : ∀ n q,D n q∈Icc 0 C) :
    ∃ (σ : ℕ→ℕ) (G : ℚ→ℝ),StrictMono σ ∧
      (∀ q,G q∈Icc 0 C) ∧ ∀ q,Tendsto (fun n=>D (σ n) q) atTop (𝓝 (G q)) := by
  classical
  let q : ℕ→ℚ := fun j=>(Encodable.decode (α:=ℚ) j).getD 0
  have hq : Surjective q := fun a=>⟨Encodable.encode a,by simp [q]⟩
  have hPick (u : ℕ→ℕ) (k : ℕ) :
      ∃ v : ℕ→ℕ,StrictMono v ∧ ∃ x∈Icc 0 C,
        Tendsto (fun i=>D (u (v i)) (q k)) atTop (𝓝 x) := by
    obtain ⟨x,hx,v,hv,hL⟩ := isCompact_Icc.tendsto_subseq (fun n=>hD (u n) (q k))
    exact ⟨v,hv,x,hx,hL⟩
  let t (u : ℕ→ℕ) (k : ℕ) := (hPick u k).choose
  let s : ℕ→ℕ→ℕ := Nat.rec id (fun k old=>old∘t old k)
  let w := fun k=>t (s k) k
  have hT (k : ℕ) : StrictMono (w k) := (hPick (s k) k).choose_spec.1
  have hStep (k : ℕ) : s (k+1)=s k∘w k := rfl
  have hS (k : ℕ) : StrictMono (s k) := by
    induction k with
    | zero => exact strictMono_id
    | succ i hi =>
      rw [hStep]
      exact hi.comp (hT i)
  let σ := fun j=>s j j
  obtain ⟨hσ,hσC⟩ := native_hofer_nested_actual_subsequences_strict_diagonal s w hS hT hStep
  have hR (a : ℚ) : ∃ x∈Icc 0 C,Tendsto (fun n=>D (σ n) a) atTop (𝓝 x) := by
    obtain ⟨k,rfl⟩ := hq a
    obtain ⟨x,hx,hL⟩ := (hPick (s k) k).choose_spec.2
    obtain ⟨v,hv,hEq⟩ := hσC (k+1)
    refine ⟨x,hx,?_⟩
    change Tendsto (fun i=>D (s (k+1) i) (q k)) atTop (𝓝 x) at hL
    refine (hL.comp hv).congr' ?_
    filter_upwards [hEq] with j hj
    exact congrArg (fun i=>D i (q k)) hj
  exact ⟨σ,fun a=>(hR a).choose,hσ,fun a=>(hR a).choose_spec.1,
    fun a=>(hR a).choose_spec.2⟩

theorem native_hofer_positive_angle_measure_Stieltjes_subsequence
    (μ : ℕ→Measure ℝ) (C : ℝ) (hC : 0≤C)
    (hMass : ∀ n,μ n univ≤ENNReal.ofReal C)
    (hSupp : ∀ n,μ n (Icc (0:ℝ) 1)ᶜ=0) :
    ∃ (σ : ℕ→ℕ) (D : StieltjesFunction ℝ),StrictMono σ ∧
      (∀ x,0≤D x ∧ D x≤C) ∧ (∀ x<0,D x=0) ∧
      (∀ x≥1,D x=D 1) ∧
      D.measure univ=ENNReal.ofReal (D 1) ∧
      (∀ x,D.measure (Iic x)=ENNReal.ofReal (D x)) ∧
      Tendsto (fun n=>(μ (σ n)).real univ) atTop (𝓝 (D 1)) ∧
      ∀ x,ContinuousAt D x→
        Tendsto (fun n=>(μ (σ n)).real (Iic x)) atTop (𝓝 (D x)) := by
  let u := fun n x=>(μ n).real (Iic x)
  have hFin (n : ℕ) (s : Set ℝ) : μ n s≠∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono (subset_univ s)).trans (hMass n))
  have hTot (n : ℕ) : (μ n).real univ≤C := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal hC] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass n)
  have hU (n : ℕ) (x : ℝ) : u n x≤(μ n).real univ :=
    measureReal_mono (subset_univ _) (hFin n _)
  have hMono (n : ℕ) : Monotone (u n) := fun _ y h=>
    measureReal_mono (Iic_subset_Iic.mpr h) (hFin n (Iic y))
  have hLeft (n : ℕ) (x : ℝ) (hx : x<0) : u n x=0 := by
    have hs : Iic x⊆(Icc (0:ℝ) 1)ᶜ := fun y hy hz=>
      not_le_of_gt hx (hz.1.trans hy)
    have h := measure_mono_null hs (hSupp n)
    simp only [u,measureReal_def,h,ENNReal.toReal_zero]
  have hRight (n : ℕ) (x : ℝ) (hx : 1≤x) : u n x=(μ n).real univ := by
    have hs : (Iic x)ᶜ⊆(Icc (0:ℝ) 1)ᶜ := fun y hy hz=>hy (hz.2.trans hx)
    have hZero := measure_mono_null hs (hSupp n)
    have h := measure_add_measure_compl (μ:=μ n) (s:=Iic x) measurableSet_Iic
    rw [hZero,add_zero] at h
    exact congrArg ENNReal.toReal h
  obtain ⟨σ,G,hσ,hG,hLim⟩ := native_measure_cdf_rational_diagonal
    (fun n q=>u n (q:ℝ)) C (fun n q=>⟨ENNReal.toReal_nonneg,(hU n q).trans (hTot n)⟩)
  let L := G 1
  have hML : Tendsto (fun n=>(μ (σ n)).real univ) atTop (𝓝 L) :=
    (hLim 1).congr (fun n=>hRight (σ n) (1:ℚ) (by norm_num))
  have hM : Monotone G := by
    intro a b hab
    exact le_of_tendsto_of_tendsto' (hLim a) (hLim b)
      (fun n=>hMono (σ n) (show (a:ℝ)≤b from by exact_mod_cast hab))
  have hG₀ (q : ℚ) (hq : (q:ℝ)<0) : G q=0 :=
    tendsto_nhds_unique (hLim q) (tendsto_const_nhds.congr (fun n=>(hLeft (σ n) q hq).symm))
  have hG₁ (q : ℚ) (hq : 1≤(q:ℝ)) : G q=L :=
    tendsto_nhds_unique (hLim q) (hML.congr (fun n=>(hRight (σ n) q hq).symm))
  have hGL (q : ℚ) : G q≤L := le_of_tendsto_of_tendsto' (hLim q) hML (fun n=>hU (σ n) q)
  let S := fun x : ℝ=>{v : ℝ|∃ q : ℚ, (q:ℝ)<x ∧ v=G q}
  let f := fun x : ℝ=>sSup (S x)
  have hne (x : ℝ) : (S x).Nonempty := by
    obtain ⟨q,_,hq⟩ := exists_rat_btwn (sub_lt_self x (zero_lt_one : (0:ℝ)<1))
    exact ⟨G q,q,hq,rfl⟩
  have hbdd (x : ℝ) : BddAbove (S x) := ⟨L,by rintro _ ⟨q,_,rfl⟩; exact hGL q⟩
  have hfm : Monotone f := by
    intro x y hj
    exact csSup_le (hne x) (fun v hv=>le_csSup (hbdd y) (by
      obtain ⟨q,hq,rfl⟩ := hv
      exact ⟨q,hq.trans_le hj,rfl⟩))
  have hf₀ (x : ℝ) : 0≤f x := by
    obtain ⟨v,q,hq,rfl⟩ := hne x
    exact (hG q).1.trans (le_csSup (hbdd x) ⟨q,hq,rfl⟩)
  have hfL (x : ℝ) : f x≤L := csSup_le (hne x) (by
    rintro _ ⟨q,_,rfl⟩
    exact hGL q)
  have hfleft (x : ℝ) (hx : x≤0) : f x=0 :=
    le_antisymm (csSup_le (hne x) (by rintro _ ⟨q,hq,rfl⟩; exact (hG₀ q (hq.trans_le hx)).le)) (hf₀ x)
  have hfright (x : ℝ) (hx : 1<x) : f x=L := by
    obtain ⟨q,hq,hqx⟩ := exists_rat_btwn hx
    refine le_antisymm (hfL x) ?_
    rw [←hG₁ q hq.le]
    exact le_csSup (hbdd x) ⟨q,hqx,rfl⟩
  let D := hfm.stieltjesFunction
  have hLo (x : ℝ) : 0≤D x := (hf₀ x).trans (hfm.le_rightLim le_rfl)
  have hHi (x : ℝ) : D x≤L :=
    (hfm.rightLim_le (lt_add_one x)).trans (hfL (x+1))
  have hx₀ (x : ℝ) (hx : x<0) : D x=0 :=
    le_antisymm ((hfm.rightLim_le (show x<x/2 by linarith)).trans
      (hfleft (x/2) (by linarith)).le) (hLo x)
  have hx₁ (x : ℝ) (hx : 1≤x) : D x=L := by
    apply tendsto_nhds_unique (hfm.tendsto_rightLim x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x<y)
    exact (hfright y (hx.trans_lt hy)).symm
  have hQL (x : ℝ) (q : ℚ) (hq : (q:ℝ)<x) : G q≤D x :=
    (le_csSup (hbdd x) (show G q∈S x from ⟨q,hq,rfl⟩)).trans (hfm.le_rightLim le_rfl)
  have hQR (x : ℝ) (q : ℚ) (hq : x<(q:ℝ)) : D x≤G q := by
    obtain ⟨y,hxy,hyq⟩ := exists_between hq
    exact (hfm.rightLim_le hxy).trans (csSup_le (hne y) (by
      rintro _ ⟨p,hp,rfl⟩
      apply hM
      exact_mod_cast (hp.trans hyq).le))
  have hAtBot : Tendsto D atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_atBot (0:ℝ)] with x (hx : x<0)
    exact (hx₀ x hx).symm
  have hAtTop : Tendsto D atTop (𝓝 L) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (1:ℝ)] with x (hx : 1≤x)
    exact (hx₁ x hx).symm
  have hTotD : D.measure univ=ENNReal.ofReal (D 1) := by
    rw [D.measure_univ hAtBot hAtTop,sub_zero,hx₁ 1 le_rfl]
  have hIicD (x : ℝ) : D.measure (Iic x)=ENNReal.ofReal (D x) := by
    rw [D.measure_Iic hAtBot,sub_zero]
  refine ⟨σ,D,hσ,fun x=>⟨hLo x,(hHi x).trans (hG 1).2⟩,hx₀,
    fun x hx=>(hx₁ x hx).trans (hx₁ 1 le_rfl).symm,hTotD,hIicD,?_,?_⟩
  · rwa [hx₁ 1 le_rfl]
  · intro x hD
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hE : {y : ℝ | a<D y}∈𝓝 x := hD (Ioi_mem_nhds ha)
      have hE' := @inter_mem ℝ (𝓝[<] x) _ _ (nhdsWithin_le_nhds hE) self_mem_nhdsWithin
      obtain ⟨y,hy,hyx⟩ := Filter.nonempty_of_mem hE'
      obtain ⟨q,hyq,hqx⟩ := exists_rat_btwn (show y<x from hyx)
      have hQ : a<G q := (show a<D y from hy).trans_le (hQR y q hyq)
      filter_upwards [(hLim q).eventually (Ioi_mem_nhds hQ)] with n hn
      exact (show a<u (σ n) q from hn).trans_le (hMono _ hqx.le)
    · intro a ha
      have hE : {y : ℝ | D y<a}∈𝓝 x := hD (Iio_mem_nhds ha)
      have hE' := @inter_mem ℝ (𝓝[>] x) _ _ (nhdsWithin_le_nhds hE) self_mem_nhdsWithin
      obtain ⟨y,hy,hxy⟩ := Filter.nonempty_of_mem hE'
      obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn (show x<y from hxy)
      have hQ : G q<a := (hQL y q hqy).trans_lt (show D y<a from hy)
      filter_upwards [(hLim q).eventually (Iio_mem_nhds hQ)] with n hn
      exact (hMono _ hxq.le).trans_lt (show u (σ n) q<a from hn)

#print axioms native_hofer_positive_angle_measure_Stieltjes_subsequence
end CannasHarness.Smooth.Ch11HoferNativeBubble

