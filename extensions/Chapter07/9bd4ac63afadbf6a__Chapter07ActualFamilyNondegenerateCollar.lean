import CannasHarness.Chapter07ActualRelativeMoserField

/-! Genuinely open nondegeneration for arbitrary smooth non-affine
native tensor families, and a uniform two-sided original-time collar
on the actual compact base. No reparametrization on [0,1]. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualFamilyNondegenerateCollar
open Ch07ActualRelativeMoserField Ch30ActualCircleCoupling
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

omit [FiniteDimensional ℝ E] in
/-- Exact preservation of pointwise radical across actual charts. -/
theorem family_form_chart_left_nondegenerate_iff (A : Form E M 2) (p : M)
    {y : E} (hy : y∈(chartAt E p).target) :
    actualNativeLeftNondegenerate (A.inChart p y) ↔
      actualNativeLeftNondegenerate (show A₂ from A ((chartAt E p).symm y)) := by
  let c := chartAt E p
  let L : E≃L[ℝ]E := (mdifferentiable_chart (I:=IE) p).symm.mfderiv hy
  have he (u v : E) : A.inChart p y ![u,v]=A (c.symm y) ![L u,L v] := by
    change A (c.symm y) (fun i=>L (![u,v] i))=_
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h u hu
    obtain ⟨v,rfl⟩ := L.surjective u
    have hv : v=0 := h v (fun w=>(he v w).trans (hu (L w)))
    rw [hv,map_zero]
  · intro h u hu
    apply L.injective
    rw [map_zero]
    apply h
    intro v
    obtain ⟨w,rfl⟩ := L.surjective v
    exact (he u w).symm.trans (hu w)

theorem family_form_left_nondegenerate_open :
    IsOpen {a : A₂ | actualNativeLeftNondegenerate a} := by
  let C := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℝ) (n:=1)
  let D : Set (E→L[ℝ] A₁) := range ((↑) : (E≃L[ℝ] A₁)→(E→L[ℝ] A₁))
  have hD : IsOpen D := ContinuousLinearEquiv.isOpen
  have he : {a : A₂ | actualNativeLeftNondegenerate a}=C ⁻¹' D := by
    ext a
    constructor
    · exact actual_native_curryLeft_invertible a
    · intro ha u hu
      change a.curryLeft.IsInvertible at ha
      obtain ⟨L,hL⟩ := ha
      apply L.injective
      rw [map_zero]
      have h : a.curryLeft u=0 := by
        apply ContinuousAlternatingMap.ext
        intro v
        have hv : v=![v 0] := by funext j; fin_cases j; rfl
        rw [hv]
        exact hu (v 0)
      change (L : E→L[ℝ] A₁) u=0
      rw [hL]
      exact h
  rw [he]
  exact hD.preimage C.continuous

def familyNondegenerateLocus (A : ℝ→Form E M 2) : Set (ℝ×M) :=
  {q | actualNativeLeftNondegenerate (show A₂ from A q.1 q.2)}

theorem family_nondegenerate_locus_open (A : ℝ→Form E M 2)
    (hA : Form.IsSmoothFamily A univ) : IsOpen (familyNondegenerateLocus A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,p⟩ hp
  let c := chartAt E p
  let U : Set (ℝ×E) := univ×ˢc.target
  let V : Set A₂ := {a | actualNativeLeftNondegenerate a}
  let B : ℝ×E→A₂ := fun z=>(A z.1).inChart p z.2
  let C : ℝ×M→ℝ×E := fun z=>(z.1,c z.2)
  have hs : p∈c.source := mem_chart_source E p
  have ht : c p∈c.target := c.map_source hs
  have hc : c.symm (c p)=p := c.left_inv hs
  have hBp : B (t,c p)∈V := by
    change actualNativeLeftNondegenerate ((A t).inChart p (c p))
    apply (family_form_chart_left_nondegenerate_iff (A t) p ht).mpr
    rw [hc]
    exact hp
  have hB : ContinuousAt B (t,c p) :=
    (hA p).continuousOn.continuousAt ((isOpen_univ.prod c.open_target).mem_nhds ⟨mem_univ _,ht⟩)
  have hC : ContinuousAt C (t,p) := continuous_fst.continuousAt.prodMk
    ((c.continuousOn.continuousAt (c.open_source.mem_nhds hs)).comp continuous_snd.continuousAt)
  have hBc : ∀ᶠ z in 𝓝 (t,p), B (C z)∈V :=
    (hB.tendsto.comp hC.tendsto).eventually (family_form_left_nondegenerate_open.mem_nhds hBp)
  filter_upwards [(c.open_source.preimage continuous_snd).mem_nhds hs,hBc] with z hz hb
  have h := (family_form_chart_left_nondegenerate_iff (A z.1) p (c.map_source hz)).mp hb
  rw [c.left_inv hz] at h
  exact h

variable [CompactSpace M]

/-- A real uniform compact interval safely inside the actual joint
nondegeneracy locus. The whole compact original manifold is used. -/
theorem family_nondegenerate_compact_time_collar (A : ℝ→Form E M 2)
    (hA : Form.IsSmoothFamily A univ) (hN : ∀ t∈timeInterval,(A t).IsNondegenerate) :
    ∃ d>(0:ℝ),∀ t∈Icc (-2*d) (1+2*d),(A t).IsNondegenerate := by
  let D := familyNondegenerateLocus A
  have hD : IsOpen D := family_nondegenerate_locus_open A hA
  have hI : timeInterval×ˢ(univ:Set M)⊆D := by
    intro z hz
    exact hN z.1 hz.1 z.2
  obtain ⟨U,V,hU,_,hT,hV,hUV⟩ := generalized_tube_lemma isCompact_Icc isCompact_univ hD hI
  have h0 : (0:ℝ)∈U := hT (by norm_num [timeInterval])
  have h1 : (1:ℝ)∈U := hT (by norm_num [timeInterval])
  obtain ⟨r₀,hr₀,hB₀⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨r₁,hr₁,hB₁⟩ := Metric.isOpen_iff.mp hU 1 h1
  let d := min r₀ r₁ /4
  have hd : 0<d := div_pos (lt_min hr₀ hr₁) (by norm_num)
  have hd₀ : 2*d<r₀ := by
    have hh : min r₀ r₁ ≤ r₀ := min_le_left _ _
    dsimp [d]
    linarith
  have hd₁ : 2*d<r₁ := by
    have hh : min r₀ r₁ ≤ r₁ := min_le_right _ _
    dsimp [d]
    linarith
  refine ⟨d,hd,?_⟩
  intro t ht p
  have htU : t∈U := by
    by_cases h0 : t<0
    · apply hB₀
      change dist t 0<r₀
      rw [Real.dist_eq,sub_zero,abs_of_neg h0]
      linarith [ht.1]
    by_cases h1 : 1<t
    · apply hB₁
      change dist t 1<r₁
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h1)]
      linarith [ht.2]
    exact hT ⟨le_of_not_gt h0,le_of_not_gt h1⟩
  exact hUV (show (t,p)∈U×ˢV from ⟨htU,hV (mem_univ _)⟩)

#print axioms family_form_chart_left_nondegenerate_iff
#print axioms family_form_left_nondegenerate_open
#print axioms family_nondegenerate_locus_open
#print axioms family_nondegenerate_compact_time_collar
end CannasHarness.Smooth.Ch07ActualFamilyNondegenerateCollar

