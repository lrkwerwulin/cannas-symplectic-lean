import CannasHarness.CodexAIGCChapter30CircleLocalDeRhamDifferential
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Set Filter
namespace CannasHarness.Smooth.Ch30Chern

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] {k : ℕ}

private def inChartAtAdd (p : B) (y : E) :
    Form E B k →+ (E [⋀^Fin k]→L[ℝ] ℝ) where
  toFun := fun A => A.inChart p y
  map_zero' := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  map_add' A D := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

/-- A pointwise finite sum of forms with locally finite carriers is smooth
where each summand is smooth. No global finite support is needed. -/
theorem locallyFinite_form_finsum_smoothOn
    (A : ι → Form E B k) (K : ι → Set B) {U : Set B}
    (hU : IsOpen U) (hK : LocallyFinite K)
    (hvan : ∀ i x, x ∉ K i → A i x = 0) (hA : ∀ i, (A i).IsSmoothOn U) :
    Form.IsSmoothOn (fun x => ∑ᶠ i, A i x) U := by
  classical
  intro p y hy
  obtain ⟨V, ⟨hyV, hVop⟩, hfin⟩ :=
    hK.exists_mem_basis (nhds_basis_opens ((chartAt E p).symm y))
  let I := hfin.toFinset
  have hWopen : IsOpen (formChartDomain (E := E) V p) := formChartDomain_open hVop p
  have hWmem : y ∈ formChartDomain (E := E) V p := ⟨hy.1, hyV⟩
  have hlocal : Form.inChart (fun x => ∑ᶠ i, A i x) p =ᶠ[𝓝 y]
      (fun z => ∑ i ∈ I, Form.inChart (A i) p z) := by
    filter_upwards [hWopen.mem_nhds hWmem] with z hz
    let x := (chartAt E p).symm z
    have hsub : Function.support (fun i => A i x) ⊆ (I : Set ι) := by
      intro i hi
      have hk : x ∈ K i := by
        by_contra h
        exact hi (hvan i x h)
      simpa only [I, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using
        (show (K i ∩ V).Nonempty from ⟨x, hk, hz.2⟩)
    have hval : (fun x => ∑ᶠ i, A i x) x = (∑ i ∈ I, A i) x := by
      simp only [Finset.sum_apply]
      exact finsum_eq_sum_of_support_subset _ hsub
    calc
      _ = Form.inChart (∑ i ∈ I, A i) p z := by
        change (Form.pullback (chartAt E p).symm (fun x => ∑ᶠ i, A i x)) z = _
        simpa only [Form.inChart, Form.pullback] using congrArg
          (fun a => a.compContinuousLinearMap
            (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm z)) hval
      _ = _ := map_sum (inChartAtAdd p z) A I
  have hs : ContDiffAt ℝ ∞ (fun z => ∑ i ∈ I, Form.inChart (A i) p z) y :=
    ContDiffAt.sum (fun i _ => (hA i p y hy).contDiffAt ((formChartDomain_open hU p).mem_nhds hy))
  exact (hs.congr_of_eventuallyEq hlocal).contDiffWithinAt

/-- The global-smooth special case. -/
theorem locallyFinite_form_finsum_smooth
    (A : ι → Form E B k) (K : ι → Set B)
    (hK : LocallyFinite K)
    (hvan : ∀ i x, x ∉ K i → A i x = 0) (hA : ∀ i, (A i).IsSmooth) :
    Form.IsSmooth (fun x => ∑ᶠ i, A i x) := by
  have hAU : ∀ i, (A i).IsSmoothOn (Set.univ : Set B) := by
    intro i p
    simpa only [Set.preimage_univ, Set.inter_univ] using hA i p
  intro p
  simpa only [Set.preimage_univ, Set.inter_univ] using
    locallyFinite_form_finsum_smoothOn A K isOpen_univ hK hvan hAU p

/-- Multiplication by a scalar with topological support inside the local
smoothness domain already effects extension by zero, on the native form. -/
theorem weighted_local_form_smoothOn [IsManifold 𝓘(ℝ,E) ∞ B]
    (A : Form E B k) {U V : Set B} {rho : B → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hA : A.IsSmoothOn (U ∩ V))
    (hrho : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ rho) (hsub : tsupport rho ⊆ U) :
    Form.IsSmoothOn (fun x => rho x • A x) V := by
  intro p y hy
  have hcoords : Form.inChart (fun x => rho x • A x) p =
      (fun z => (rho ∘ (chartAt E p).symm) z • A.inChart p z) := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [hcoords]
  by_cases h : (chartAt E p).symm y ∈ U
  · have hS : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm
        (formChartDomain (E := E) (U ∩ V) p) :=
      contMDiffOn_chart_symm.mono inter_subset_left
    have hC : ContDiffOn ℝ ∞ (rho ∘ (chartAt E p).symm)
        (formChartDomain (E := E) (U ∩ V) p) :=
      contMDiffOn_iff_contDiffOn.mp (hrho.contMDiffOn.comp hS (fun _ hx => hx.2))
    have hyUV : y ∈ formChartDomain (E := E) (U ∩ V) p :=
      ⟨hy.1, h, hy.2⟩
    exact (((hC.smul (hA p)) y hyUV).contDiffAt
      ((formChartDomain_open (hU.inter hV) p).mem_nhds hyUV)).contDiffWithinAt
  · have hVo : IsOpen (tsupport rho)ᶜ := (isClosed_tsupport rho).isOpen_compl
    have hyV : y ∈ formChartDomain (E := E) (tsupport rho)ᶜ p :=
      ⟨hy.1, fun hm => h (hsub hm)⟩
    have hzero : (fun z => (rho ∘ (chartAt E p).symm) z • A.inChart p z) =ᶠ[𝓝 y]
        (fun _ => (0 : E [⋀^Fin k]→L[ℝ] ℝ)) := by
      filter_upwards [(formChartDomain_open hVo p).mem_nhds hyV] with z hz
      have hzrho : rho ((chartAt E p).symm z) = 0 := by
        by_contra hne
        exact hz.2 (subset_closure hne)
      simp [hzrho]
    exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt

/-- The smoothness part of the partition-of-unity Čech contraction. -/
theorem subordinate_finsum_form_smoothOn [IsManifold 𝓘(ℝ,E) ∞ B]
    {S : Set B} (rho : SmoothPartitionOfUnity ι 𝓘(ℝ,E) B S)
    {U : ι → Set B} {V : Set B} (hU : ∀ i, IsOpen (U i)) (hV : IsOpen V)
    (hsub : rho.IsSubordinate U)
    (A : ι → Form E B k) (hA : ∀ i, (A i).IsSmoothOn (U i ∩ V)) :
    Form.IsSmoothOn (fun x => ∑ᶠ i, rho i x • A i x) V := by
  apply locallyFinite_form_finsum_smoothOn (fun i x => rho i x • A i x)
    (fun i => Function.support (rho i)) hV rho.locallyFinite
  · intro i x hx
    have hz : rho i x = 0 := by simpa only [Function.mem_support, not_not] using hx
    simp [hz]
  · intro i
    exact weighted_local_form_smoothOn (A i) (hU i) hV (hA i) (rho i).contMDiff (hsub i)

#print axioms locallyFinite_form_finsum_smoothOn
#print axioms locallyFinite_form_finsum_smooth
#print axioms weighted_local_form_smoothOn
#print axioms subordinate_finsum_form_smoothOn

end CannasHarness.Smooth.Ch30Chern
