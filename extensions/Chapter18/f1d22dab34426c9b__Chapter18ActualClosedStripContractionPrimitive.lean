import CannasHarness.Chapter18ActualNativeClosedOneFormHomotopyEndpoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Cannas §18.1 p114:b009 for a given genuine smooth contraction on
a closed time strip and an open spatial part of the original
manifold. The clock is flattened before the literal finite integral.
No original extension, fixed basepoint during the homotopy, or
topological-to-smooth approximation is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18RadialPrimitive
open Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

/-- Original manifold points throughout, with the orientation
constant at zero and identity at one. No relative requirement. -/
structure ActualNativeSmoothContractionOn (Γ : ℝ×M→M) (U : Set M) (p : M) : Prop where
  open_set : IsOpen U
  center_mem : p∈U
  smooth_within : ContMDiffOn IP IE ∞ Γ ((Icc (0:ℝ) 1)×ˢU)
  stays : MapsTo Γ ((Icc (0:ℝ) 1)×ˢU) U
  constant_at_zero : ∀ x∈U, Γ (0,x)=p
  identity_at_one : ∀ x∈U, Γ (1,x)=x

def actualClosedStripFlattenedHomotopy (Γ : ℝ×M→M) : ℝ×M→M :=
  fun q => Γ (Real.smoothTransition q.1,q.2)

omit [IsManifold IE ∞ M] in
theorem actual_closed_strip_flattened_smoothOn
    (Γ : ℝ×M→M) {U : Set M}
    (hΓ : ContMDiffOn IP IE ∞ Γ ((Icc (0:ℝ) 1)×ˢU)) :
    ContMDiffOn IP IE ∞ (actualClosedStripFlattenedHomotopy Γ) ((univ : Set ℝ)×ˢU) := by
  let j : ℝ×M→ℝ×M := fun q => (Real.smoothTransition q.1,q.2)
  have hθ : ContMDiff IR IR ∞ Real.smoothTransition := Real.smoothTransition.contDiff.contMDiff
  have hj : ContMDiff IP IP ∞ j := (hθ.comp contMDiff_fst).prodMk contMDiff_snd
  exact hΓ.comp hj.contMDiffOn (fun q hq =>
    ⟨⟨Real.smoothTransition.nonneg q.1,Real.smoothTransition.le_one q.1⟩,hq.2⟩)

omit [IsManifold IE ∞ M] in
theorem actual_closed_strip_flattened_endpoints_stay
    {Γ : ℝ×M→M} {U : Set M} {p : M} (hΓ : ActualNativeSmoothContractionOn (E:=E) Γ U p) :
    (∀ x∈U, actualClosedStripFlattenedHomotopy Γ (0,x)=p) ∧
    (∀ x∈U, actualClosedStripFlattenedHomotopy Γ (1,x)=x) ∧
    ∀ (t : ℝ) (x : M), x∈U → actualClosedStripFlattenedHomotopy Γ (t,x)∈U := by
  refine ⟨?_,?_,fun t x hx => hΓ.stays ⟨⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩,hx⟩⟩
  · intro x hx
    simpa only [actualClosedStripFlattenedHomotopy,Real.smoothTransition.zero] using hΓ.constant_at_zero x hx
  · intro x hx
    simpa only [actualClosedStripFlattenedHomotopy,Real.smoothTransition.one] using hΓ.identity_at_one x hx

def actualSmoothContractionPrimitive (a : Form E M 1) (Γ : ℝ×M→M) (p x : M) : ℝ :=
  let H := actualClosedStripFlattenedHomotopy Γ
  actualNativeHomotopyClockIntegral a H x-actualNativeHomotopyClockIntegral a H p

omit [IsManifold IE ∞ M] in
private theorem actual_real_smooth_difference_on
    {P Q : M→ℝ} {U : Set M} (hP : ContMDiffOn IE IR ∞ P U) (hQ : ContMDiffOn IE IR ∞ Q U) :
    ContMDiffOn IE IR ∞ (fun z => P z-Q z) U := by
  have h : ContMDiff (ModelWithCorners.prod IR IR) IR ∞ (fun q : ℝ×ℝ => q.1-q.2) := by
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ)-(ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contMDiff
  exact h.comp_contMDiffOn (hP.prodMk hQ)

variable [FiniteDimensional ℝ E]

/-- Actual scalar and actual original manifold derivative under a
given smooth contraction, with no supplied primitive. -/
theorem actual_smooth_contraction_closed_one_form_primitive
    (a : Form E M 1) (haS : Form.IsSmooth a) (haC : Form.IsClosed a)
    {Γ : ℝ×M→M} {U : Set M} {p : M} (hΓ : ActualNativeSmoothContractionOn (E:=E) Γ U p) :
    let P := actualSmoothContractionPrimitive a Γ p
    ContMDiffOn IE IR ∞ P U ∧ P p=0 ∧
      ∀ x∈U, ∀ u : TangentSpace IE x, mfderiv IE IR P x u=a x ![u] := by
  let H := actualClosedStripFlattenedHomotopy Γ
  let G := actualNativeHomotopyClockIntegral a H
  have hH := actual_closed_strip_flattened_smoothOn Γ hΓ.smooth_within
  obtain ⟨hG,hD⟩ := actual_native_homotopy_one_form_endpoint_onOpen a haS haC H hΓ.open_set hH
  obtain ⟨h0,h1,_⟩ := actual_closed_strip_flattened_endpoints_stay hΓ
  have hS : ContMDiffOn IE IR ∞ (fun x : M => G x-G p) U := actual_real_smooth_difference_on hG contMDiffOn_const
  refine ⟨hS,sub_self _,?_⟩
  intro x hx u
  have he0 : (fun z => H (0,z)) =ᶠ[𝓝 x] (fun _ : M => p) := by
    filter_upwards [hΓ.open_set.mem_nhds hx] with z hz
    exact h0 z hz
  have he1 : (fun z => H (1,z)) =ᶠ[𝓝 x] (id : M→M) := by
    filter_upwards [hΓ.open_set.mem_nhds hx] with z hz
    exact h1 z hz
  let d1 : E→L[ℝ]E := mfderiv IE IE (fun z : M => H (1,z)) x
  let d0 : E→L[ℝ]E := mfderiv IE IE (fun z : M => H (0,z)) x
  let a' : M→E [⋀^Fin 1]→L[ℝ]ℝ := fun z => a z
  have hDer : (show ℝ from (mfderiv IE IR G x) u) =
      a' (H (1,x)) ![d1 u]-a' (H (0,x)) ![d0 u] := hD x hx u
  have hd1 : d1=ContinuousLinearMap.id ℝ E := by
    change mfderiv IE IE (fun z : M => H (1,z)) x=_
    rw [he1.mfderiv_eq (I:=IE) (I':=IE),mfderiv_id]
    rfl
  have hd0 : d0=0 := by
    change mfderiv IE IE (fun z : M => H (0,z)) x=0
    rw [he0.mfderiv_eq (I:=IE) (I':=IE),mfderiv_const]
  have hp1 : H (1,x)=x := h1 x hx
  have hp0 : H (0,x)=p := h0 x hx
  rw [hd1,hd0,hp1,hp0] at hDer
  change mfderiv IE IR G x u=a x ![u]-a p ![(0:E)] at hDer
  have hz : a p ![(0:E)]=0 := (a p).map_coord_zero (0:Fin 1) rfl
  rw [hz,sub_zero] at hDer
  have hgD : MDifferentiableAt IE IR G x :=
    (hG.contMDiffAt (hΓ.open_set.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDnorm : (mfderiv IE IR (G - fun _ : M => G p) x : E→L[ℝ]ℝ)=mfderiv IE IR G x := by
    rw [mfderiv_sub hgD (mdifferentiableAt_const (I:=IE) (I':=IR)),mfderiv_const,sub_zero]
  exact (DFunLike.congr_fun hDnorm u).trans hDer

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem actual_smooth_contraction_normalized_primitive_unique
    {Γ : ℝ×M→M} {U : Set M} {p : M} (hΓ : ActualNativeSmoothContractionOn (E:=E) Γ U p)
    (P Q : M→ℝ) (hPS : ContMDiffOn IE IR ∞ P U) (hQS : ContMDiffOn IE IR ∞ Q U)
    (hP0 : P p=0) (hQ0 : Q p=0)
    (hD : ∀ x∈U, ∀ u : TangentSpace IE x, mfderiv IE IR P x u=mfderiv IE IR Q x u) :
    EqOn P Q U := by
  let D : M→ℝ := P-Q
  let H := actualClosedStripFlattenedHomotopy Γ
  have hDS : ContMDiffOn IE IR ∞ D U := actual_real_smooth_difference_on hPS hQS
  have hZero (z : M) (hz : z∈U) : mfderiv IE IR D z=0 := by
    have hp := (hPS.contMDiffAt (hΓ.open_set.mem_nhds hz)).mdifferentiableAt (by simp)
    have hq := (hQS.contMDiffAt (hΓ.open_set.mem_nhds hz)).mdifferentiableAt (by simp)
    change mfderiv IE IR (P-Q) z=0
    rw [mfderiv_sub hp hq]
    apply ContinuousLinearMap.ext
    intro u
    change (show ℝ from mfderiv IE IR P z u)-(show ℝ from mfderiv IE IR Q z u)=0
    rw [hD z hz u,sub_self]
  have hH := actual_closed_strip_flattened_smoothOn Γ hΓ.smooth_within
  obtain ⟨h0,h1,hStay⟩ := actual_closed_strip_flattened_endpoints_stay hΓ
  intro x hx
  let γ : ℝ→M := fun r => H (r,x)
  have hj : ContMDiff IR IP ∞ (fun r : ℝ => (r,x)) := contMDiff_id.prodMk contMDiff_const
  have hγ : ContMDiff IR IE ∞ γ := contMDiffOn_univ.mp
    (hH.comp hj.contMDiffOn (fun _ _ => ⟨mem_univ _,hx⟩))
  have hDγ (t : ℝ) : ContMDiffAt IE IR ∞ D (γ t) :=
    hDS.contMDiffAt (hΓ.open_set.mem_nhds (hStay t x hx))
  have hF (t : ℝ) : DifferentiableAt ℝ (D ∘ γ) t :=
    ((hDγ t).comp t hγ.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hF' (t : ℝ) : deriv (D ∘ γ) t=0 := by
    have ht := mfderiv_comp t ((hDγ t).mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,hZero (γ t) (hStay t x hx)] at ht
    rw [←fderiv_apply_one_eq_deriv,ht]
    rfl
  have he := is_const_of_deriv_eq_zero hF hF' 1 0
  change D (H (1,x))=D (H (0,x)) at he
  have hx1 : H (1,x)=x := h1 x hx
  have hx0 : H (0,x)=p := h0 x hx
  rw [hx1,hx0] at he
  change P x-Q x=P p-Q p at he
  rw [hP0,hQ0,sub_self] at he
  exact sub_eq_zero.mp he

theorem actual_smoothly_contracted_open_hamiltonian_of_preserving_germs
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      x∈V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    {Γ : ℝ×M→M} {U : Set M} {p : M} (hΓ : ActualNativeSmoothContractionOn (E:=E) Γ U p) :
    ∃ P : M→ℝ, ContMDiffOn IE IR ∞ P U ∧ P p=0 ∧
      ∀ x∈U, ∀ u : TangentSpace IE x, Form.eval₂ w.form x (X x) u=mfderiv IE IR P x u := by
  have hCover : ActualOriginalLocalFlowCover X := by
    intro x
    obtain ⟨Φ,T,V,hx,hF,_⟩ := hLocal x
    exact ⟨Φ,T,V,hx,hF⟩
  have hS := actual_local_flow_cover_contraction_smooth w X hCover
  have hC := actual_preserving_local_flow_cover_contraction_closed w X hLocal
  obtain ⟨h1,h0,hD⟩ := actual_smooth_contraction_closed_one_form_primitive _ hS hC hΓ
  refine ⟨actualSmoothContractionPrimitive (actualOriginalLeftContraction w X) Γ p,h1,h0,?_⟩
  intro x hx u
  exact (actualOriginalLeftContraction_eval w X x u).symm.trans (hD x hx u).symm

#print axioms actual_closed_strip_flattened_smoothOn
#print axioms actual_closed_strip_flattened_endpoints_stay
#print axioms actual_smooth_contraction_closed_one_form_primitive
#print axioms actual_smooth_contraction_normalized_primitive_unique
#print axioms actual_smoothly_contracted_open_hamiltonian_of_preserving_germs
end CannasHarness.Smooth.Ch18RadialPrimitive
