import CannasHarness.Chapter30ActualCechSmoothWeights
import CannasHarness.CodexAIGCContact
import CannasHarness.Chapter16LocalExteriorCalculus

/-! Native differential-form germ and genuine patch cutoff
operations. The chart coefficient away from the valid overlap
is never required to be smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] {k : ℕ}
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Expose the common model fiber without changing the native section. -/
abbrev bookNativeFormView (A : Form E B k) : B → (E [⋀^Fin k]→L[ℝ]ℝ) := fun x => A x

theorem book_native_cech_inChart_eventuallyEq
    (A A' : Form E B k) (b : B) (y : E) (hy : y∈(chartAt E b).target)
    (h : bookNativeFormView A =ᶠ[𝓝 ((chartAt E b).symm y)] bookNativeFormView A') :
    Form.inChart A b =ᶠ[𝓝 y] Form.inChart A' b := by
  let c := chartAt E b
  have hc : ContinuousAt c.symm y :=
    (c.continuousOn_symm y hy).continuousAt (c.open_target.mem_nhds hy)
  filter_upwards [h.comp_tendsto hc.tendsto] with z hz
  change A (c.symm z)=A' (c.symm z) at hz
  change (A (c.symm z)).compContinuousLinearMap (mfderiv IB IB c.symm z)=_
  rw [hz]
  rfl

/-- The exact native exterior derivative depends only on the
actual germ, including at an original chart overlap. -/
theorem book_native_cech_exterior_eventuallyEq
    (A A' : Form E B k) (b : B) (h : bookNativeFormView A =ᶠ[𝓝 b] bookNativeFormView A') :
    bookNativeFormView (Form.exteriorDerivative A) =ᶠ[𝓝 b]
      bookNativeFormView (Form.exteriorDerivative A') := by
  filter_upwards [eventually_eventually_nhds.2 h] with p hp
  let c := chartAt E p
  have hs : p∈c.source := mem_chart_source E p
  have ht : c p∈c.target := c.map_source hs
  have hp' : bookNativeFormView A =ᶠ[𝓝 (c.symm (c p))] bookNativeFormView A' := (c.left_inv hs).symm ▸ hp
  have hE : Form.inChart A p =ᶠ[𝓝 (c p)] Form.inChart A' p :=
    book_native_cech_inChart_eventuallyEq A A' p (c p) ht hp'
  change (extDerivWithin (Form.inChart A p) c.target (c p)).compContinuousLinearMap (mfderiv IB IB c p)=_
  rw [hE.extDerivWithin_eq_nhds]
  rfl

theorem book_native_cech_smoothOn_univ (A : Form E B k) :
    A.IsSmoothOn univ ↔ A.IsSmooth := by
  unfold Form.IsSmoothOn Form.IsSmooth
  simp only [preimage_univ,inter_univ]

theorem book_native_cech_smoothOn_from_local_germs
    (A : Form E B k) (U : Set B)
    (h : ∀ x∈U,∃ C : Form E B k,C.IsSmooth ∧ bookNativeFormView A =ᶠ[𝓝 x] bookNativeFormView C) :
    A.IsSmoothOn U := by
  intro b y hy
  let c := chartAt E b
  obtain ⟨C,hC,he⟩ := h (c.symm y) hy.2
  have hE := book_native_cech_inChart_eventuallyEq A C b y hy.1 he
  exact (((hC b).contDiffAt (c.open_target.mem_nhds hy.1)).congr_of_eventuallyEq hE).contDiffWithinAt

variable [IsManifold 𝓘(ℝ,E) ∞ B]

/-- A true globally smooth scalar cutoff with topological
support in V multiplies a section smooth only on U∩V.
The result is smooth on U, with no extension assumption. -/
theorem book_native_cech_patch_weight_smoothOn
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V)
    (f : B→ℝ) (hf : ContMDiff IB IR ∞ f) (hS : tsupport f⊆V)
    (A : Form E B k) (hA : A.IsSmoothOn (U∩V)) :
    Form.IsSmoothOn (fun x => f x • A x : Form E B k) U := by
  intro b y hy
  let c := chartAt E b
  let r : E→ℝ := f ∘ c.symm
  have hC : ContMDiffAt IB IB ∞ c.symm y :=
    (contMDiffOn_chart_symm (I:=IB) (x:=b)).contMDiffAt (c.open_target.mem_nhds hy.1)
  have hR : ContDiffAt ℝ ∞ r y := (hf.contMDiffAt.comp y hC).contDiffAt
  have hF : Form.inChart (fun x => f x • A x) b=fun q => r q • Form.inChart A b q := by
    funext z
    ext t
    rfl
  rw [hF]
  by_cases hyV : c.symm y∈V
  · let W : Set E := c.target∩c.symm ⁻¹' (U∩V)
    have hWo : IsOpen W := c.symm.isOpen_inter_preimage (hU.inter hV)
    have hAw : ContDiffAt ℝ ∞ (Form.inChart A b) y :=
      (hA b).contDiffAt (hWo.mem_nhds ⟨hy.1,hy.2,hyV⟩)
    exact (hR.smul hAw).contDiffWithinAt
  · have hz : f =ᶠ[𝓝 (c.symm y)] (0:B→ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hyV (hS h))
    have he : (fun z => r z • Form.inChart A b z) =ᶠ[𝓝 y]
        (0:E→(E [⋀^Fin k]→L[ℝ]ℝ)) := by
      filter_upwards [hz.comp_tendsto hC.continuousAt.tendsto] with z h
      change r z=0 at h
      rw [h,zero_smul]
      rfl
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]

/-- A genuinely smooth native global form agrees with every
patch-smooth form on an actual neighborhood of the chosen point. -/
theorem book_native_cech_patch_form_global_germ
    (U : Set B) (hU : IsOpen U) (A : Form E B k) (hA : A.IsSmoothOn U)
    (p : B) (hp : p∈U) :
    ∃ C : Form E B k,C.IsSmooth ∧ bookNativeFormView A =ᶠ[𝓝 p] bookNativeFormView C := by
  have hd : Disjoint Uᶜ ({p}:Set B) := by simpa [disjoint_singleton_right] using hp
  obtain ⟨b,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (M:=B) (n:=(⊤:ℕ∞)) IB hU.isClosed_compl isClosed_singleton hd
  have hsup : tsupport (b:B→ℝ)⊆U := by
    intro x hx
    by_contra h
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    exact h0.filter_mono (nhds_le_nhdsSet h)
  let C : Form E B k := fun x => b x • A x
  have hC : C.IsSmooth :=
    (book_native_cech_smoothOn_univ C).mp
      (book_native_cech_patch_weight_smoothOn univ U isOpen_univ hU b b.contMDiff hsup A
        (by simpa only [univ_inter] using hA))
  have hOne : ∀ᶠ x in 𝓝 p,b x=1 := by simpa only [nhdsSet_singleton] using h1
  exact ⟨C,hC,hOne.mono fun x hx => by
    change A x=b x • A x
    rw [hx,one_smul]⟩

/-- Differentiating a genuinely locally smooth form is again
smooth on the same original patch. -/
theorem book_native_cech_patch_exterior_smoothOn
    (U : Set B) (hU : IsOpen U) (A : Form E B k) (hA : A.IsSmoothOn U) :
    (Form.exteriorDerivative A).IsSmoothOn U := by
  apply book_native_cech_smoothOn_from_local_germs
  intro p hp
  obtain ⟨C,hC,he⟩ := book_native_cech_patch_form_global_germ U hU A hA p hp
  exact ⟨Form.exteriorDerivative C,Ch16LocalExteriorCalculus.exteriorDerivative_isSmooth C hC,
    book_native_cech_exterior_eventuallyEq A C p he⟩

#print axioms book_native_cech_exterior_eventuallyEq
#print axioms book_native_cech_smoothOn_from_local_germs
#print axioms book_native_cech_patch_weight_smoothOn
#print axioms book_native_cech_patch_form_global_germ
#print axioms book_native_cech_patch_exterior_smoothOn
end CannasHarness.Smooth.Ch30NativeChern
