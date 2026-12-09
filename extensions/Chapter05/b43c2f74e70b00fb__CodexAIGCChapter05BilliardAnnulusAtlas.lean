import CannasHarness.CodexAIGCChapter05BilliardAnnulusSet
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

abbrev CovectorLine := ℝ →L[ℝ] ℝ

theorem isOpen_strictCovector : IsOpen {p : CovectorLine | |p 1| < 1} := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous
  exact isOpen_lt (continuous_abs.comp h) continuous_const

def strictCovectorOpens : TopologicalSpace.Opens CovectorLine := ⟨_,isOpen_strictCovector⟩

theorem strictCovector_nonempty : Nonempty strictCovectorOpens := by
  refine ⟨⟨0,?_⟩⟩
  change |(0 : ℝ)| < 1
  norm_num

def annulusChart (L : ℝ) [Fact (0 < L)] (a : ℝ) :
    OpenPartialHomeomorph (BilliardAnnulus L) Phase :=
  (AddCircle.openPartialHomeomorphCoe L a).symm.prod
    (strictCovectorOpens.openPartialHomeomorphSubtypeCoe strictCovector_nonempty)

@[simp] theorem annulusChart_source (L : ℝ) [Fact (0 < L)] (a : ℝ) :
    (annulusChart L a).source = ({(a : AddCircle L)}ᶜ ×ˢ univ) := rfl

@[simp] theorem annulusChart_target (L : ℝ) [Fact (0 < L)] (a : ℝ) :
    (annulusChart L a).target = (Ioo a (a+L) ×ˢ {p : CovectorLine | |p 1| < 1}) := by
  unfold annulusChart
  rw [OpenPartialHomeomorph.prod_target]
  congr 1
  exact strictCovectorOpens.openPartialHomeomorphSubtypeCoe_target _

theorem annulusChart_chartForm {L : ℝ} [Fact (0 < L)] (a : ℝ) (p : BilliardAnnulus L) :
    annulusChart L a p = (↑(AddCircle.equivIco L a p.1), p.2.val) := rfl

theorem annulusChart_target_phaseStrip {L : ℝ} [Fact (0 < L)] (a : ℝ)
    (q : Phase) (hq : q ∈ (annulusChart L a).target) : q ∈ phaseStrip := by
  rw [annulusChart_target] at hq
  exact hq.2

theorem annulusChart_inverse_quotient {L : ℝ} [Fact (0 < L)] (a : ℝ)
    (q : Phase) (hq : q ∈ (annulusChart L a).target) :
    (annulusChart L a).symm q =
      annulusQuotient L q (annulusChart_target_phaseStrip a q hq) := by
  have hq' : |q.2 1| < 1 := by
    have h' : q ∈ Ioo a (a+L) ×ˢ {p : CovectorLine | |p 1| < 1} := by rwa [← annulusChart_target]
    exact h'.2
  refine Prod.ext rfl (Subtype.ext ?_)
  change (↑((strictCovectorOpens.openPartialHomeomorphSubtypeCoe strictCovector_nonempty).symm q.2) : CovectorLine) = q.2
  exact (strictCovectorOpens.openPartialHomeomorphSubtypeCoe strictCovector_nonempty).right_inv
    (by rwa [strictCovectorOpens.openPartialHomeomorphSubtypeCoe_target])

/-- Arc-length translation on real phase space. -/
def phaseTranslate (c : ℝ) (q : Phase) : Phase := (q.1+c,q.2)

theorem phaseTranslate_eq_add (c : ℝ) (q : Phase) : phaseTranslate c q = q + (c,0) := by
  exact Prod.ext rfl (add_zero q.2).symm

theorem contDiff_phaseTranslate (c : ℝ) : ContDiff ℝ ∞ (phaseTranslate c) := by
  simp only [funext (phaseTranslate_eq_add c)]
  exact contDiff_id.add contDiff_const

theorem hasFDerivAt_phaseTranslate (c : ℝ) (q : Phase) :
    HasFDerivAt (phaseTranslate c) (ContinuousLinearMap.id ℝ Phase) q := by
  simp only [funext (phaseTranslate_eq_add c)]
  exact (hasFDerivAt_id q).add_const (c,0)

theorem annulusQuotient_translate {L : ℝ} (q : Phase) (hq : q ∈ phaseStrip) (n : ℤ)
    (h'q : phaseTranslate (n • L) q ∈ phaseStrip) :
    annulusQuotient L (phaseTranslate (n • L) q) h'q = annulusQuotient L q hq := by
  exact Prod.ext (coe_addCircle_eq_iff_zsmul.mpr ⟨n,rfl⟩) rfl

/-- Two genuine quotient charts differ around every point of their overlap
by one fixed integer translation. This is an equality of germs, not just a
pointwise relation with an integer varying arbitrarily. -/
theorem annulusChart_transition_eventually_translation (L : ℝ) [Fact (0 < L)]
    (a b : ℝ) (q : Phase)
    (hq : q ∈ ((annulusChart L a).symm.trans (annulusChart L b)).source) :
    ∃ n : ℤ, ((annulusChart L a).symm.trans (annulusChart L b) : Phase → Phase)
      =ᶠ[𝓝 q] phaseTranslate (n • L) := by
  let ea := annulusChart L a
  let eb := annulusChart L b
  have hqa : q ∈ ea.target := hq.1
  have hqb : ea.symm q ∈ eb.source := hq.2
  let r := eb (ea.symm q)
  have hr : r ∈ eb.target := eb.map_source hqb
  have hrQ := annulusChart_inverse_quotient b r hr
  have hqQ := annulusChart_inverse_quotient a q hqa
  have hre : eb.symm r = ea.symm q := eb.left_inv hqb
  have hco : (r.1 : AddCircle L) = (q.1 : AddCircle L) :=
    congrArg Prod.fst (hrQ.symm.trans (hre.trans hqQ))
  obtain ⟨n,hn⟩ := coe_addCircle_eq_iff_zsmul.mp hco
  have hq1 : q.1 + n • L ∈ Ioo b (b+L) := by
    rw [← hn]
    have ht := hr
    rw [annulusChart_target] at ht
    exact ht.1
  have hnear : ∀ᶠ q' : Phase in 𝓝 q, q'.1 + n • L ∈ Ioo b (b+L) :=
    ((isOpen_Ioo (a := b) (b := b+L)).preimage (continuous_fst.add continuous_const)).mem_nhds hq1
  have hsource : ∀ᶠ q' in 𝓝 q, q' ∈ (ea.symm.trans eb).source :=
    (ea.symm.trans eb).open_source.mem_nhds hq
  refine ⟨n,?_⟩
  filter_upwards [hsource,hnear] with q' hq' hnear'
  have hta : q' ∈ ea.target := hq'.1
  have htb : ea.symm q' ∈ eb.source := hq'.2
  let s := phaseTranslate (n • L) q'
  have hta' := hta
  rw [annulusChart_target] at hta'
  have hs : s ∈ eb.target := by
    rw [annulusChart_target]
    exact ⟨hnear',hta'.2⟩
  have h1 := annulusChart_inverse_quotient a q' hta
  have h2 := annulusChart_inverse_quotient b s hs
  have he : eb.symm s = ea.symm q' := h2.trans
    ((annulusQuotient_translate q' hta'.2 n hta'.2).trans h1.symm)
  change eb (ea.symm q') = s
  rw [← he,eb.right_inv hs]

theorem annulusChart_transition_contDiff (L : ℝ) [Fact (0 < L)] (a b : ℝ) :
    ContDiffOn ℝ ∞ ((annulusChart L a).symm.trans (annulusChart L b))
      ((annulusChart L a).symm.trans (annulusChart L b)).source := by
  intro q hq
  obtain ⟨n,hn⟩ := annulusChart_transition_eventually_translation L a b q hq
  exact ((contDiff_phaseTranslate (n • L)).contDiffAt.congr_of_eventuallyEq hn).contDiffWithinAt

theorem annulusChart_transition_hasFDerivAt (L : ℝ) [Fact (0 < L)] (a b : ℝ)
    (q : Phase) (hq : q ∈ ((annulusChart L a).symm.trans (annulusChart L b)).source) :
    HasFDerivAt ((annulusChart L a).symm.trans (annulusChart L b) : Phase → Phase)
      (ContinuousLinearMap.id ℝ Phase) q := by
  obtain ⟨n,hn⟩ := annulusChart_transition_eventually_translation L a b q hq
  exact (hasFDerivAt_phaseTranslate (n • L) q).congr_of_eventuallyEq hn

def annulusChartCut (L : ℝ) (p : BilliardAnnulus L) : ℝ :=
  annulusRepresentative L p.1 - L/2

theorem mem_annulusChartCut (L : ℝ) [Fact (0 < L)] (p : BilliardAnnulus L) :
    p ∈ (annulusChart L (annulusChartCut L p)).source := by
  rw [annulusChart_source]
  refine ⟨?_,mem_univ _⟩
  intro hEq
  let x := annulusRepresentative L p.1
  let a := annulusChartCut L p
  have hL : 0 < L := Fact.out
  have hx : x ∈ Ico a (a+L) := by
    change x - L/2 ≤ x ∧ x < (x-L/2)+L
    constructor <;> linarith
  have ha : a ∈ Ico a (a+L) := ⟨le_rfl,by linarith⟩
  have he : (x : AddCircle L) = (a : AddCircle L) := (annulusRepresentative_spec L p.1).trans hEq
  have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx ha).mp he
  change x = x-L/2 at hh
  linarith

instance billiardAnnulusChartedSpace (L : ℝ) [Fact (0 < L)] : ChartedSpace Phase (BilliardAnnulus L) where
  atlas := range (annulusChart L)
  chartAt p := annulusChart L (annulusChartCut L p)
  mem_chart_source := mem_annulusChartCut L
  chart_mem_atlas p := ⟨annulusChartCut L p,rfl⟩

instance billiardAnnulusManifold (L : ℝ) [Fact (0 < L)] :
    IsManifold 𝓘(ℝ,Phase) ∞ (BilliardAnnulus L) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  rcases he with ⟨a,rfl⟩
  rcases he' with ⟨b,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id_eq,Set.range_id,inter_univ,id_eq] using
      annulusChart_transition_contDiff L a b

end CannasHarness.Smooth.Ch05Billiard
