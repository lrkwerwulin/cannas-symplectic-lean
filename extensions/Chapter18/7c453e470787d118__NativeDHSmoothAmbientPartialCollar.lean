import NativeDHTranslationFlowCollar
import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.CannasSix.Ch18.ImmersedLevelSmoothReflection
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! The genuine smooth open partial product collar on the entire regular
level, from the actual ambient normalizing flow. Forward time runs along
the normal field; inverse time is exactly minus the moment, reflected
into the actual immersed level atlas by the native D theorem. No smooth
inverse is assumed. This is the ambient, not the symplectic, part of
Cannas da Silva, Lemma 30.6, p.193/PDF leaf 201 b005. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth (SmoothVectorField Isotopy)
open CannasHarness.Smooth.Ch18ImmersedLevel
open NativeDHTranslationFlowCollar
namespace NativeDHSmoothAmbientPartialCollar

variable {E EZ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {μ : M → ℝ} [ChartedSpace EZ (ZeroLevel μ)] [IsManifold 𝓘(ℝ,EZ) ∞ (ZeroLevel μ)]

local notation "IE" => 𝓘(ℝ,E)
local notation "IZ" => 𝓘(ℝ,EZ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,EZ) 𝓘(ℝ,ℝ)
local notation "Z" => ZeroLevel μ

local instance collarCharts : ChartedSpace (EZ × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd EZ ℝ) (Z × ℝ))

/-- The exact saturated smooth ambient level collar with smooth inverse,
on the *original* moment strip. Only the normalizing smooth isotopy is
supplied; the full product diffeomorphism is constructed explicitly. -/
theorem exists_smooth_partial_collar_of_normalized_isotopy
    (hμ : ContMDiff IE IR ∞ μ) (r : ℝ) (hr : 0 < r) (z₀ : Z)
    (hLevel : ContMDiff IZ IE ∞ (Subtype.val : Z → M))
    (hInj : ∀ z : Z, Function.Injective (mfderiv IZ IE (Subtype.val : Z → M) z))
    (ρ : Isotopy E M) (A : NormalizedLocalFlow μ r)
    (hA : ∀ (t : ℝ) (x : M), A.flow (t,x) = ρ.atTime t x) :
    ∃ e : OpenPartialHomeomorph M (Z × ℝ),
      e.source = Strip μ (r/2) ∧ e.target = univ ×ˢ TimeBand r ∧
      ContMDiffOn IE IC ∞ e e.source ∧ ContMDiffOn IC IE ∞ e.symm e.target ∧
      (∀ x ∈ e.source, (e x).2 = μ x) ∧ (∀ z : Z, e (z : M) = (z,0)) ∧
      (∀ p ∈ e.target, e.symm p = ρ.atTime p.2 p.1) := by
  classical
  let S := Strip μ (r/2)
  let I := TimeBand r
  let C : (Z × I) ≃ₜ S := flowCollarHomeomorph A hr hμ.continuous
  let P : Set (Z × ℝ) := univ ×ˢ I
  let J (q : Z × ℝ) : M := ρ.atTime q.2 q.1
  let G (x : M) : Z := if hx : x ∈ S then (C.symm ⟨x,hx⟩).1 else z₀
  let W (x : M) : Z × ℝ := (G x,μ x)
  have hS : IsOpen S := isOpen_lt hμ.continuous.abs continuous_const
  have hP : IsOpen P := isOpen_univ.prod isOpen_Ioo
  have hJ : ContMDiff IC IE ∞ J :=
    ρ.smooth.comp ((hLevel.comp contMDiff_fst).prodMk contMDiff_snd)
  have hfor (q : Z × ℝ) (hq : q ∈ P) :
      J q = (C (q.1,⟨q.2,hq.2⟩) : M) := (hA q.2 q.1).symm
  have hMaps : MapsTo J P S := by
    intro q hq
    rw [hfor q hq]
    exact (C (q.1,⟨q.2,hq.2⟩)).property
  have hRead (q : Z × ℝ) (hq : q ∈ P) : μ (J q) = q.2 :=
    (congrArg μ (hfor q hq)).trans (flowCollar_readout A hr (q.1,⟨q.2,hq.2⟩))
  have hBack (x : M) (hx : x ∈ S) : (G x : M) = ρ.atTime (-μ x) x := by
    dsimp only [G]
    rw [dif_pos hx]
    exact hA (-μ x) x
  let amb (x : M) := ρ.atTime (-μ x) x
  have hAmb : ContMDiff IE IE ∞ amb := ρ.smooth.comp (contMDiff_id.prodMk hμ.neg)
  have hGAmb : ContMDiffOn IE IE ∞ ((Subtype.val : Z → M) ∘ G) S :=
    hAmb.contMDiffOn.congr hBack
  have hG : ContMDiffOn IE IZ ∞ G S := by
    intro x hx
    exact (contMDiffAt_subtype_of_ambient_immersion (F := E) G x
      hLevel.contMDiffAt (hInj (G x)) ((hGAmb x hx).contMDiffAt (hS.mem_nhds hx))).contMDiffWithinAt
  have hW : ContMDiffOn IE IC ∞ W S := hG.prodMk hμ.contMDiffOn
  have hMapBack : MapsTo W S P := fun x hx ↦ ⟨mem_univ _,abs_lt.mp hx⟩
  have hLeft (q : Z × ℝ) (hq : q ∈ P) : W (J q) = q := by
    have hj := hMaps hq
    have hC : (⟨J q,hj⟩ : S) = C (q.1,⟨q.2,hq.2⟩) := Subtype.ext (hfor q hq)
    have h1 : G (J q) = q.1 := by
      change (if h : J q ∈ S then (C.symm ⟨J q,h⟩).1 else z₀) = q.1
      rw [dif_pos hj,hC,C.symm_apply_apply]
    exact Prod.ext h1 (hRead q hq)
  have hRight (x : M) (hx : x ∈ S) : J (W x) = x := by
    let q := C.symm ⟨x,hx⟩
    have hq : (q.2 : ℝ) = μ x := rfl
    have hWq : W x = (q.1,(q.2 : ℝ)) := by
      refine Prod.ext ?_ (show (W x).2 = (q.2 : ℝ) from hq.symm)
      change (if h : x ∈ S then (C.symm ⟨x,h⟩).1 else z₀) = q.1
      rw [dif_pos hx]
    have hqP : (q.1,(q.2 : ℝ)) ∈ P := ⟨mem_univ _,q.2.property⟩
    calc
      J (W x) = J (q.1,(q.2 : ℝ)) := congrArg J hWq
      _ = (C q : M) := hfor _ hqP
      _ = x := congrArg Subtype.val (C.apply_symm_apply ⟨x,hx⟩)
  let q : OpenPartialHomeomorph (Z × ℝ) M :=
    { toFun := J
      invFun := W
      source := P
      target := S
      map_source' := hMaps
      map_target' := hMapBack
      left_inv' := hLeft
      right_inv' := hRight
      open_source := hP
      open_target := hS
      continuousOn_toFun := hJ.continuous.continuousOn
      continuousOn_invFun := hW.continuousOn }
  refine ⟨q.symm,rfl,rfl,hW,hJ.contMDiffOn,fun _ _ ↦ rfl,?_,fun _ _ ↦ rfl⟩
  intro z
  have hp : (z,(0 : ℝ)) ∈ P := ⟨mem_univ _,by
    apply abs_lt.mp
    rw [abs_zero]
    linarith only [hr]⟩
  have h := hLeft (z,0) hp
  change W (ρ.atTime 0 (z : M)) = (z,0) at h
  rw [ρ.starts] at h
  exact h

end NativeDHSmoothAmbientPartialCollar
