import CannasHarness.Chapter09TransportedAtlas

/-! Infrastructure used for the actual Lagrangian image in original §4.1.
The codomain is the literal range subtype with its ambient subspace
topology. Its native charts come from the given embedding, not from
an assumed manifold or isomorphism of the twisted image. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch04NativeEmbeddedRange

variable {D V H N P : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace D N]
  [TopologicalSpace P] [ChartedSpace H P]
  {I : ModelWithCorners ℝ V H} {f : N → P}
local notation "ID" => 𝓘(ℝ,D)

@[implicit_reducible]
def rangeChart (hf : IsEmbedding f) : ChartedSpace D (Set.range f) :=
  Ch09TransportedAtlas.chartedSpace hf.toHomeomorph.symm (ContinuousLinearEquiv.refl ℝ D)

theorem rangeManifold [IsManifold ID ∞ N] (hf : IsEmbedding f) :
    letI := rangeChart (D := D) hf
    IsManifold ID ∞ (Set.range f) :=
  Ch09TransportedAtlas.manifold hf.toHomeomorph.symm (ContinuousLinearEquiv.refl ℝ D)

def rangeParam (hf : IsEmbedding f) :
    letI := rangeChart (D := D) hf
    N ≃ₘ⟮ID,ID⟯ (Set.range f) := by
  letI := rangeChart (D := D) hf
  exact (Ch09TransportedAtlas.diffeomorph hf.toHomeomorph.symm
    (ContinuousLinearEquiv.refl ℝ D)).symm

theorem rangeParam_value (hf : IsEmbedding f) (x : N) :
    letI := rangeChart (D := D) hf
    (rangeParam (D := D) hf x).val = f x := by
  letI := rangeChart (D := D) hf
  change (hf.toHomeomorph x).val = f x
  rfl

theorem range_value_param_inv (hf : IsEmbedding f) (y : Set.range f) :
    letI := rangeChart (D := D) hf
    f ((rangeParam (D := D) hf).symm y) = y.val := by
  letI := rangeChart (D := D) hf
  let e := rangeParam (D := D) hf
  exact (rangeParam_value (D := D) hf (e.symm y)).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply y))

theorem rangeInclusion_contMDiff (hf : IsEmbedding f) (hs : ContMDiff ID I ∞ f) :
    letI := rangeChart (D := D) hf
    ContMDiff ID I ∞ (Subtype.val : Set.range f → P) := by
  letI := rangeChart (D := D) hf
  let e := rangeParam (D := D) hf
  have heq : f ∘ e.symm = (Subtype.val : Set.range f → P) :=
    funext (range_value_param_inv (D := D) hf)
  rw [← heq]
  exact hs.comp e.symm.contMDiff

section DiffeomorphJets
variable {D' H' Q : Type*} [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [TopologicalSpace H'] [TopologicalSpace Q] [ChartedSpace H' Q]
  {I' : ModelWithCorners ℝ D' H'}

theorem native_diffeo_jet_left (d : P ≃ₘ⟮I,I'⟯ Q) (x : P) (u : TangentSpace I x) :
    mfderiv I' I d.symm (d x) (mfderiv I I' d x u) = u := by
  have hs : (d.symm : Q → P) ∘ d = id := funext d.symm_apply_apply
  have hc := mfderiv_comp x ((d.symm.contMDiff (d x)).mdifferentiableAt (by simp))
    ((d.contMDiff x).mdifferentiableAt (by simp))
  have eqD : (mfderiv I' I d.symm (d x)).comp (mfderiv I I' d x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
    hc.symm.trans ((mfderiv_congr hs).trans mfderiv_id)
  exact congrArg (fun L : V →L[ℝ] V => L u) eqD

theorem native_diffeo_jet_right (d : P ≃ₘ⟮I,I'⟯ Q) (x : P)
    (v : TangentSpace I' (d x)) :
    mfderiv I I' d x (mfderiv I' I d.symm (d x) v) = v := by
  have hs := native_diffeo_jet_left d.symm (d x) v
  have h := d.symm_apply_apply x
  change mfderiv I I' d (d.symm (d x)) (mfderiv I' I d.symm (d x) v) = v at hs
  rw [h] at hs
  exact hs

end DiffeomorphJets

theorem rangeInclusion_param_jet (hf : IsEmbedding f) (hs : ContMDiff ID I ∞ f)
    (x : N) (u : TangentSpace ID x) :
    letI := rangeChart (D := D) hf
    let e := rangeParam (D := D) hf
    mfderiv ID I (Subtype.val : Set.range f → P) (e x) (mfderiv ID ID e x u) =
      mfderiv ID I f x u := by
  letI := rangeChart (D := D) hf
  let e := rangeParam (D := D) hf
  have heq : (Subtype.val : Set.range f → P) ∘ e = f := funext (rangeParam_value (D := D) hf)
  have hc := mfderiv_comp x
    (((rangeInclusion_contMDiff hf hs) (e x)).mdifferentiableAt (by simp))
    ((e.contMDiff x).mdifferentiableAt (by simp))
  have hD : (mfderiv ID I ((Subtype.val : Set.range f → P) ∘ e) x : D →L[ℝ] V) =
      mfderiv ID I f x := mfderiv_congr (I := ID) (I' := I) (x := x) heq
  exact congrArg (fun L : D →L[ℝ] V => L u) (hc.symm.trans hD)

theorem rangeInclusion_jet_range (hf : IsEmbedding f) (hs : ContMDiff ID I ∞ f)
    (x : N) :
    letI := rangeChart (D := D) hf
    Set.range (mfderiv ID I (Subtype.val : Set.range f → P) (rangeParam (D := D) hf x)) =
      Set.range (mfderiv ID I f x) := by
  letI := rangeChart (D := D) hf
  let e := rangeParam (D := D) hf
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨mfderiv ID ID e.symm (e x) u,?_⟩
    exact (rangeInclusion_param_jet hf hs x (mfderiv ID ID e.symm (e x) u)).symm.trans
      (congrArg (fun w : D => mfderiv ID I (Subtype.val : Set.range f → P) (e x) w)
        (native_diffeo_jet_right e x u))
  · rintro ⟨u,rfl⟩
    exact ⟨mfderiv ID ID e x u,rangeInclusion_param_jet hf hs x u⟩

theorem rangeInclusion_jet_injective (hf : IsEmbedding f) (hs : ContMDiff ID I ∞ f)
    (hi : ∀ x, Injective (mfderiv ID I f x)) :
    letI := rangeChart (D := D) hf
    ∀ y : Set.range f, Injective (mfderiv ID I (Subtype.val : Set.range f → P) y) := by
  letI := rangeChart (D := D) hf
  let e := rangeParam (D := D) hf
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  intro u v huv
  let K := mfderiv ID ID e.symm (e x)
  have hc (w : D) : mfderiv ID I (Subtype.val : Set.range f → P) (e x) w =
      mfderiv ID I f x (K w) := by
    exact (congrArg (fun v : D => mfderiv ID I (Subtype.val : Set.range f → P) (e x) v)
      (native_diffeo_jet_right e x w)).symm.trans (rangeInclusion_param_jet hf hs x (K w))
  have he : K u = K v := hi x ((hc u).symm.trans (huv.trans (hc v)))
  have hd := congrArg (fun w : D => mfderiv ID ID e x w) he
  exact (native_diffeo_jet_right e x u).symm.trans (hd.trans (native_diffeo_jet_right e x v))

#print axioms rangeManifold
#print axioms rangeInclusion_contMDiff
#print axioms rangeInclusion_jet_range
#print axioms rangeInclusion_jet_injective
end CannasHarness.Smooth.Ch04NativeEmbeddedRange
