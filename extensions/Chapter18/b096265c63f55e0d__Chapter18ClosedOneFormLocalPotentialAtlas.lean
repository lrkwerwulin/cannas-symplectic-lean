import CannasHarness.Chapter18LocalPotentialTopologicalTransport
import CannasHarness.Chapter18ActualClosedOneFormNativePrimitive

/-! The local potential atlas extracted from an original smooth closed
one-form, with genuine native derivative and computed overlap constancy. -/

set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff Manifold

namespace CannasHarness.Smooth.Ch18PathPrimitive

open CannasHarness.Smooth.Ch18RadialPrimitive
open CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Native zero derivative implies literal local constancy, independent of
connectivity of the full open set and proved on an actual chart ball. -/
theorem actual_zero_native_differential_locally_constant
    {U : Set M} (hU : IsOpen U) {f : M → ℝ} (hf : ContMDiffOn IE IR ∞ f U)
    (hD : ∀ x ∈ U, ∀ v : TangentSpace IE x, mfderiv IE IR f x v = 0)
    {p : M} (hp : p ∈ U) : f =ᶠ[𝓝 p] fun _ => f p := by
  let c := chartAt E p
  have hpS : p ∈ c.source := mem_chart_source E p
  let V := c.target ∩ c.symm ⁻¹' U
  have hVo : IsOpen V := c.symm.isOpen_inter_preimage hU
  have hcp : c p ∈ V := ⟨c.map_source hpS, by simpa only [mem_preimage,c.left_inv hpS] using hp⟩
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hcp)
  let B := Metric.ball (c p) r
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBc : c p ∈ B := Metric.mem_ball_self hr
  have hBcD : B ⊆ c.target := fun _ hy => (hB hy).1
  have hMap : MapsTo c.symm B U := fun _ hy => (hB hy).2
  let g : E → ℝ := f ∘ c.symm
  have hSmooth : ContMDiffOn IE IR ∞ g B := hf.comp
    ((contMDiffOn_chart_symm (I:=IE) (x:=p)).mono hBcD) hMap
  have hDiff : DifferentiableOn ℝ g B := hSmooth.contDiffOn.differentiableOn (by simp)
  have hZero (y : E) (hy : y ∈ B) : fderiv ℝ g y = 0 := by
    have hCalc := mfderiv_comp (f:=c.symm) (g:=f) y
      ((hf.contMDiffAt (hU.mem_nhds (hMap hy))).mdifferentiableAt (by simp))
      ((mdifferentiable_chart (I:=IE) p).mdifferentiableAt_symm (hBcD hy))
    rw [← mfderiv_eq_fderiv]
    change mfderiv IE IR (f ∘ c.symm) y = 0
    rw [hCalc]
    ext v
    exact hD _ (hMap hy) _
  have hConst : Set.EqOn g (fun _ => g (c p)) B :=
    hBo.eqOn_of_fderiv_eq ((convex_ball (c p) r).isPreconnected)
      hDiff (differentiableOn_const _) (fun y hy => by rw [hZero y hy,fderiv_const_apply]) hBc rfl
  let P := c.source ∩ c ⁻¹' B
  have hPo : IsOpen P := c.isOpen_inter_preimage hBo
  have hpP : p ∈ P := ⟨hpS,hBc⟩
  filter_upwards [hPo.mem_nhds hpP] with x hx
  calc
    f x = g (c x) := (congrArg f (c.left_inv hx.1)).symm
    _ = g (c p) := hConst hx.2
    _ = f p := congrArg f (c.left_inv hpS)

omit [IsManifold IE ∞ M] in
theorem actual_native_real_linear_pair_smoothOn
    (b : (ℝ × ℝ) →L[ℝ] ℝ) {f g : M → ℝ} {U : Set M}
    (hf : ContMDiffOn IE IR ∞ f U) (hg : ContMDiffOn IE IR ∞ g U) :
    ContMDiffOn IE IR ∞ (fun x => b (f x,g x)) U := by
  have h : ContMDiff (ModelWithCorners.prod IR IR) IR ∞ b := by
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact b.contDiff.contMDiff
  exact h.comp_contMDiffOn (hf.prodMk hg)

variable [FiniteDimensional ℝ E]

/-- An actual native local potential near a point of the original open set. -/
structure ActualNativePotentialPatch (a : Form E M 1) (U : Set M) (p : U) where
  domain : Set M
  potential : M → ℝ
  open_domain : IsOpen domain
  mem_domain : (p : M) ∈ domain
  domain_subset : domain ⊆ U
  smooth : ContMDiffOn IE IR ∞ potential domain
  differential : ∀ x ∈ domain, ∀ v : TangentSpace IE x,
    mfderiv IE IR potential x v = a x ![v]

theorem actual_native_potential_patch_nonempty
    (a : Form E M 1) (haS : a.IsSmooth) (haC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) (p : U) : Nonempty (ActualNativePotentialPatch a U p) := by
  let c := chartAt E (p : M)
  have hpS : (p : M) ∈ c.source := mem_chart_source E (p : M)
  let V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.symm.isOpen_inter_preimage hU
  have hpV : c p ∈ V := ⟨c.map_source hpS, by
    simpa only [mem_preimage,c.left_inv hpS] using p.prop⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
  let B := Metric.ball (c p) r
  have hy : c p ∈ B := Metric.mem_ball_self hr
  have hStar := (convex_ball (c p) r).starConvex hy
  have hTarget : B ⊆ c.target := fun _ hy' => (hs hy').1
  obtain ⟨hP,_,hD⟩ := actual_closed_one_form_has_native_star_radial_primitive a haS haC
    (p : M) (c p) (U:=B) Metric.isOpen_ball hStar hTarget hy
  refine ⟨⟨_,_,actual_star_radial_native_chart_patch_open _ _ Metric.isOpen_ball,
    ⟨hpS,hy⟩,?_,hP,hD⟩⟩
  intro x hx
  have hm := (hs hx.2).2
  change c.symm (c x) ∈ U at hm
  simpa only [c.left_inv hx.1] using hm

noncomputable def actualNativePotentialPatch
    (a : Form E M 1) (haS : a.IsSmooth) (haC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) (p : U) : ActualNativePotentialPatch a U p :=
  Classical.choice (actual_native_potential_patch_nonempty a haS haC hU p)

omit [FiniteDimensional ℝ E] in
theorem actual_native_local_potential_overlap
    {a : Form E M 1} {U : Set M} {p q : U}
    (P : ActualNativePotentialPatch a U p) (Q : ActualNativePotentialPatch a U q)
    {x : M} (hp : x ∈ P.domain) (hq : x ∈ Q.domain) :
    (fun y => P.potential y - Q.potential y) =ᶠ[𝓝 x]
      fun _ => P.potential x - Q.potential x := by
  have hO := P.open_domain.inter Q.open_domain
  have hS : ContMDiffOn IE IR ∞ (P.potential - Q.potential) (P.domain ∩ Q.domain) :=
    actual_native_real_linear_pair_smoothOn
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
      (P.smooth.mono inter_subset_left) (Q.smooth.mono inter_subset_right)
  apply actual_zero_native_differential_locally_constant hO hS _ ⟨hp,hq⟩
  intro y hy v
  have hP := (P.smooth.contMDiffAt (P.open_domain.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hQ := (Q.smooth.contMDiffAt (Q.open_domain.mem_nhds hy.2)).mdifferentiableAt (by simp)
  rw [mfderiv_sub hP hQ]
  change (show ℝ from mfderiv IE IR P.potential y v) - (show ℝ from mfderiv IE IR Q.potential y v) = 0
  rw [P.differential y hy.1 v,Q.differential y hy.2 v,sub_self]

/-- The atlas on the true open subtype, with native derivatives witnessed by
the corresponding ambient potentials. -/
noncomputable def actualClosedOneFormLocalPotentialAtlas
    (a : Form E M 1) (haS : a.IsSmooth) (haC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) : LocalPotentialAtlas U where
  domain i := ((↑) : U → M) ⁻¹' (actualNativePotentialPatch a haS haC hU i).domain
  potential i x := (actualNativePotentialPatch a haS haC hU i).potential x
  isOpen_domain i := (actualNativePotentialPatch a haS haC hU i).open_domain.preimage
    continuous_subtype_val
  mem_domain i := (actualNativePotentialPatch a haS haC hU i).mem_domain
  transition i j x hi hj := (continuous_subtype_val.continuousAt (x:=x)).eventually
      (actual_native_local_potential_overlap (actualNativePotentialPatch a haS haC hU i)
        (actualNativePotentialPatch a haS haC hU j) hi hj)

#print axioms actual_zero_native_differential_locally_constant
#print axioms actual_native_potential_patch_nonempty
#print axioms actual_native_local_potential_overlap
#print axioms actualClosedOneFormLocalPotentialAtlas

end CannasHarness.Smooth.Ch18PathPrimitive
