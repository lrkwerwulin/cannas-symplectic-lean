import CannasHarness.Chapter30ActualNativeMarkedAtlasAdapter

/-! Two actual native chart presentations of one principal action have
the genuine descended comparison in both directions. Local sections are
the ones reconstructed from the original trivializations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

universe u v
variable {G F H Z K Y L : Type*} {B : Type u} {Q : Type v}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace Y] [ChartedSpace K Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace Q] [ChartedSpace L Q]
  {π : Z→B} {φ : SmoothAction ℝ G F Z} {q : Y→Q} {χ : SmoothAction ℝ G K Y}
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,K)
local notation "IQ" => 𝓘(ℝ,L)
local notation "RawA" => BookNativeRawRealPrincipalCharts (H:=H) π φ
local notation "RawC" => BookNativeRawRealPrincipalCharts (H:=L) q χ

theorem BookNativeRawRealPrincipalCharts.projection_surjective (A : RawA) :
    Surjective π := by
  intro b
  obtain ⟨k,hk⟩ := A.cover.covers b
  exact ⟨A.sec k b,A.secProject k b hk⟩

/-- Exact equality of actual projection fibers and action orbits,
derived from the two literal coordinates of the same chart. -/
theorem BookNativeRawRealPrincipalCharts.same_fiber (A : RawA) {z w : Z}
    (h : π w=π z) : ∃ g : G,φ.action g z=w := by
  obtain ⟨i,hi⟩ := A.cover.covers (π z)
  have hw : π w∈A.cover.opens i := h.symm ▸ hi
  refine ⟨A.coord i w*(A.coord i z)⁻¹,?_⟩
  calc
    _=φ.action (A.coord i w * (A.coord i z)⁻¹) (φ.action (A.coord i z) (A.sec i (π z))) :=
      congrArg (φ.action (A.coord i w * (A.coord i z)⁻¹)) (A.coordRecovers i z hi).symm
    _=φ.action (A.coord i w) (A.sec i (π w)) := by
      rw [←φ.mul,mul_assoc,inv_mul_cancel,mul_one,h]
    _=w := A.coordRecovers i w hw

/-- Descent has genuine smoothness in the target's existing atlas,
checked by composing with actual local sections. -/
theorem BookNativeRawRealPrincipalCharts.smooth_of_projection_comp (A : RawA)
    (h : B→Q) (hTotal : ContMDiff IF IQ ∞ (h ∘ π)) :
    ContMDiff IB IQ ∞ h := by
  intro b
  obtain ⟨i,hi⟩ := A.cover.covers b
  have hn := (A.cover.open_opens i).mem_nhds hi
  have hLocal := hTotal.contMDiffAt.comp b ((A.secSmooth i).contMDiffAt hn)
  apply hLocal.congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  change h y=h (π (A.sec i y))
  rw [A.secProject i y hy]

/-- The native equivariant total-space diffeomorphism descends to the
true original base manifolds, with both exact projection diagrams. -/
theorem book_native_raw_principal_quotient_diffeomorph (A : RawA) (C : RawC)
    (e : Diffeomorph IF IY Z Y ∞) (hE : ∀ g z,e (φ.action g z)=χ.action g (e z)) :
    ∃ f : Diffeomorph IB IQ B Q ∞, (∀ z,f (π z)=q (e z)) ∧
      ∀ y,f.symm (q y)=π (e.symm y) := by
  classical
  let s (b : B) : Z := (A.projection_surjective b).choose
  let t (a : Q) : Y := (C.projection_surjective a).choose
  have hS (b : B) : π (s b)=b := (A.projection_surjective b).choose_spec
  have hT (a : Q) : q (t a)=a := (C.projection_surjective a).choose_spec
  let f := fun b => q (e (s b))
  let g := fun a => π (e.symm (t a))
  have eInv (a : G) (y : Y) : e.symm (χ.action a y)=φ.action a (e.symm y) := by
    apply e.injective
    change e (e.symm (χ.action a y))=e (φ.action a (e.symm y))
    rw [e.apply_symm_apply,hE,e.apply_symm_apply]
  have hF (z : Z) : f (π z)=q (e z) := by
    obtain ⟨a,ha⟩ := A.same_fiber (hS (π z))
    change q (e (s (π z)))=q (e z)
    rw [←ha,hE,C.projectionInvariant]
  have hG (y : Y) : g (q y)=π (e.symm y) := by
    obtain ⟨a,ha⟩ := C.same_fiber (hT (q y))
    change π (e.symm (t (q y)))=π (e.symm y)
    rw [←ha,eInv,A.projectionInvariant]
  have hf : ContMDiff IB IQ ∞ f := by
    apply A.smooth_of_projection_comp
    rw [show f ∘ π=q ∘ e from funext hF]
    exact C.projectionSmooth.comp e.contMDiff
  have hg : ContMDiff IQ IB ∞ g := by
    apply C.smooth_of_projection_comp
    rw [show g ∘ q=π ∘ e.symm from funext hG]
    exact A.projectionSmooth.comp e.symm.contMDiff
  have hgf (b : B) : g (f b)=b := by
    change g (q (e (s b)))=b
    rw [hG,e.symm_apply_apply,hS]
  have hfg (a : Q) : f (g a)=a := by
    change f (π (e.symm (t a)))=a
    rw [hF,e.apply_symm_apply,hT]
  exact ⟨⟨⟨f,g,hgf,hfg⟩,hf,hg⟩,hF,hG⟩

/-- Pullback along the actual projection is injective because each
point has a genuine smooth local section with true derivative right
inverse. The claim holds for all alternating degrees. -/
theorem BookNativeRawRealPrincipalCharts.pullback_injective (A : RawA) (k : ℕ) :
    Injective (fun (Omega : Form H B k) => Form.pullback (E:=F) π Omega) := by
  intro Omega η h
  funext b
  apply ContinuousAlternatingMap.ext
  intro w
  obtain ⟨i,hi⟩ := A.cover.covers b
  let z := A.sec i b
  let L : F→L[ℝ]H := mfderiv IF IB π z
  let R : H→L[ℝ]F := mfderiv IB IF (A.sec i) b
  have hz : π z=b := A.secProject i b hi
  have hn := (A.cover.open_opens i).mem_nhds hi
  have he : π ∘ A.sec i =ᶠ[𝓝 b] id :=
    eventuallyEq_of_mem hn (A.secProject i)
  have hD : (show H→L[ℝ]H from mfderiv IB IB (π ∘ A.sec i) b)=L.comp R :=
    mfderiv_comp b (A.projectionSmooth.mdifferentiableAt (by simp))
      ((A.secSmooth i).contMDiffAt hn |>.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq (I:=IB) (I':=IB),mfderiv_id] at hD
  have hVec : (fun j => L (R (w j)))=w :=
    funext (fun j => (DFunLike.congr_fun hD (w j)).symm)
  have hh := DFunLike.congr_fun (congrFun h z) (fun j => R (w j))
  change Omega (π z) (fun j => L (R (w j)))=η (π z) (fun j => L (R (w j))) at hh
  rwa [hz,hVec] at hh

#print axioms BookNativeRawRealPrincipalCharts.projection_surjective
#print axioms BookNativeRawRealPrincipalCharts.same_fiber
#print axioms BookNativeRawRealPrincipalCharts.smooth_of_projection_comp
#print axioms book_native_raw_principal_quotient_diffeomorph
#print axioms BookNativeRawRealPrincipalCharts.pullback_injective
end CannasHarness.Smooth.Ch30NativeChern
