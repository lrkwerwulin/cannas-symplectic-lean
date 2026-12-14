import CannasHarness.Chapter30ActualNativeEmbeddedCorestriction

/-! Local lifts and sections used for the actual smooth stages comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSmoothQuotientDescent

variable {A B C X Y Z : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace X] [ChartedSpace A X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace Y] [ChartedSpace B Y]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace Z] [ChartedSpace C Z]
local notation "IA" => 𝓘(ℝ,A)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℝ,C)

/-- A section near every point, into the same actual source manifold. -/
def HasLocalSmoothSections (p : X → Y) : Prop :=
  ∀ y : Y, ∃ s : Y → X, ContMDiffAt IB IA ∞ s y ∧ p ∘ s =ᶠ[𝓝 y] id

theorem smooth_descend (p : X → Y) (hp : HasLocalSmoothSections (A := A) (B := B) p)
    (f : Y → Z) (h : ContMDiff IA IC ∞ (f ∘ p)) : ContMDiff IB IC ∞ f := by
  intro y
  obtain ⟨s,hs,he⟩ := hp y
  refine ((h.contMDiffAt (x := s y)).comp y hs).congr_of_eventuallyEq ?_
  filter_upwards [he] with v hv
  exact (congrArg f hv).symm

theorem localSections_comp (p : X → Y) (q : Y → Z)
    (hp : HasLocalSmoothSections (A := A) (B := B) p)
    (hq : HasLocalSmoothSections (A := B) (B := C) q) :
    HasLocalSmoothSections (A := A) (B := C) (q ∘ p) := by
  intro z
  obtain ⟨v,hv,ev⟩ := hq z
  obtain ⟨s,hs,es⟩ := hp (v z)
  refine ⟨s ∘ v,hs.comp z hv,?_⟩
  filter_upwards [ev,hv.continuousAt.eventually es] with z hz hw
  exact (congrArg q hw).trans hz

/-- At a point, embedded corestriction needs only continuity of the
actual lift and smoothness of its ambient composite. -/
theorem embedded_lift_germ [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
    [IsManifold IB ∞ Y] [IsManifold IC ∞ Z]
    (i : Y → Z) (hi : ContMDiff IB IC ∞ i)
    (hdi : ∀ y : Y, Injective (show B →L[ℝ] C from mfderiv IB IC i y))
    (f : X → Y) (x : X) (hf : ContinuousAt f x)
    (h : ContMDiffAt IA IC ∞ (i ∘ f) x) : ContMDiffAt IA IB ∞ f x := by
  obtain ⟨r,_,hr,he⟩ := Ch30NativeChern.book_native_immersion_ambient_smooth_left_germ
    i hi (f x) (hdi (f x))
  refine (hr.comp x h).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually he] with a ha
  exact ha.symm

/-- Pointwise-surjective tangent lift at a representative selected by
the actual local section. No global section or chosen smooth inverse. -/
theorem tangent_lift_at_section (p : X → Y) (hp : ContMDiff IA IB ∞ p)
    (s : Y → X) (y : Y) (hs : ContMDiffAt IB IA ∞ s y)
    (he : p ∘ s =ᶠ[𝓝 y] id) :
    p (s y) = y ∧ Surjective (show A →L[ℝ] B from mfderiv IA IB p (s y)) := by
  refine ⟨he.eq_of_nhds,?_⟩
  intro v
  refine ⟨mfderiv IB IA s y v,?_⟩
  have hc := mfderiv_comp (I := IB) (I' := IA) (I'' := IB) y
    (hp.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

theorem pullback_injective_of_localSections {k : ℕ}
    (p : X → Y) (hp : ContMDiff IA IB ∞ p)
    (hs : HasLocalSmoothSections (A := A) (B := B) p) :
    Injective (Form.pullback (E := A) (F := B) (k := k) p) := by
  intro ωA η h
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨s,hd,he⟩ := hs y
  obtain ⟨hy,ht⟩ := tangent_lift_at_section p hp s y hd he
  choose u hu using fun i ↦ ht (v i)
  have hh := congrArg (fun t : Form A X k ↦ t (s y) u) h
  change ωA (p (s y)) (fun i ↦ (show A →L[ℝ] B from mfderiv IA IB p (s y)) (u i)) =
    η (p (s y)) (fun i ↦ (show A →L[ℝ] B from mfderiv IA IB p (s y)) (u i)) at hh
  calc
    ωA y v = ωA (p (s y)) v := congrArg (fun z ↦ ωA z v) hy.symm
    _ = η (p (s y)) v := by simpa only [hu] using hh
    _ = η y v := congrArg (fun z ↦ η z v) hy

/-- Native differential form chain rule with the same model derivatives. -/
theorem stage_form_pullback_comp {k : ℕ} (f : X → Y) (g : Y → Z)
    (hf : ContMDiff IA IB ∞ f) (hg : ContMDiff IB IC ∞ g) (ωA : Form C Z k) :
    (Form.pullback (g ∘ f) ωA : Form A X k) =
      Form.pullback f (Form.pullback (E := B) g ωA) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hd := mfderiv_comp (I := IA) (I' := IB) (I'' := IC) x
    (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  change ωA (g (f x)) (fun j ↦ (show A →L[ℝ] C from mfderiv IA IC (g ∘ f) x) (v j)) =
    ωA (g (f x)) (fun j ↦ (show B →L[ℝ] C from mfderiv IB IC g (f x))
      ((show A →L[ℝ] B from mfderiv IA IB f x) (v j)))
  rw [hd]
  rfl

#print axioms smooth_descend
#print axioms localSections_comp
#print axioms embedded_lift_germ
#print axioms tangent_lift_at_section
#print axioms pullback_injective_of_localSections
#print axioms stage_form_pullback_comp
end CannasHarness.Smooth.Ch24ActualSmoothQuotientDescent
