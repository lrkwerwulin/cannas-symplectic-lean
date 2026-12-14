import CannasHarness.Chapter30MarkedCompactLocalInjectivity
import CannasHarness.Chapter30MarkedAffineCompactEquivariance

/-! The native partial equivalence on an injective open set glues
the actual local inverse maps. Smoothness of the global restricted
inverse is checked on a genuine open overlap around each image. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function
open scoped ContDiff Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem marked_glue_actual_local_affine_diffeomorphs
    {f : X → Y} {V : Set X} (hV : IsOpen V) (hInj : InjOn f V)
    (hF : ContDiffOn ℝ ∞ f V)
    (hLoc : ∀ p ∈ V, ∃ d : OpenPartialHomeomorph X Y,
      p ∈ d.source ∧ (d : X → Y) = f ∧ ContDiffOn ℝ ∞ d.symm d.target) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = V ∧ e.target = f '' V ∧
      (e : X → Y) = f ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hOpen : IsOpenMap (V.restrict f) := by
    intro s hs
    have ho : IsOpen ((Subtype.val : V → X) '' s) := hV.isOpenMap_subtype_val _ hs
    have hsV : (Subtype.val : V → X) '' s ⊆ V := by
      rintro _ ⟨p,hp,rfl⟩
      exact p.property
    have hI := marked_open_image_of_local_realizations ho (fun p hp => by
      obtain ⟨d,hp',hd,_⟩ := hLoc p (hsV hp)
      exact ⟨d,hp',hd⟩)
    rw [Set.restrict_eq,Set.image_comp]
    exact hI
  let P := Set.InjOn.toPartialEquiv f V hInj
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict P hF.continuousOn hOpen hV
  have heS : e.source = V := rfl
  have heT : e.target = f '' V := rfl
  have heF : (e : X → Y) = f := rfl
  refine ⟨e,heS,heT,heF,hF,?_⟩
  intro y hy
  let p := e.symm y
  have hp : p ∈ V := heS ▸ e.map_target hy
  obtain ⟨d,hdP,hdF,hdSmooth⟩ := hLoc p hp
  have hdY : d p = y := (congrFun hdF p).trans (e.right_inv hy)
  have hyD : y ∈ d.target := hdY ▸ d.map_source hdP
  have hI : IsOpen (d '' (d.source ∩ V)) := d.isOpen_image_source_inter hV
  have hyI : y ∈ d '' (d.source ∩ V) := ⟨p,⟨hdP,hp⟩,hdY⟩
  have hEq : (e.symm : Y → X) =ᶠ[𝓝 y] d.symm := by
    filter_upwards [hI.mem_nhds hyI] with z hz
    obtain ⟨x,hx,rfl⟩ := hz
    have hxE : x ∈ e.source := heS.symm ▸ hx.2
    have hxEq : d x = e x := congrFun hdF x
    calc
      e.symm (d x) = e.symm (e x) := congrArg e.symm hxEq
      _ = x := e.left_inv hxE
      _ = d.symm (d x) := (d.left_inv hx.1).symm
  have hD := (hdSmooth y hyD).contDiffAt (d.open_target.mem_nhds hyD)
  exact (hD.congr_of_eventuallyEq hEq).contDiffWithinAt

end Cannas.ActualCoisotropicAffine
