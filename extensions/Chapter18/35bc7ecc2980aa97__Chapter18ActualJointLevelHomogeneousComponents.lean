import CannasHarness.Chapter18ActualJointLevelAdditiveAction
import Mathlib.Topology.Connected.Clopen

/-! The chosen finite composition of actual flows has invertible
orbit derivative at the origin. Genuine inverse charts make all
orbits open. Connectedness and the partition then identify each
orbit with its exact level component. No supplied rank or orbit atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7700000
noncomputable section
open Set Filter Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow Ch06RiemannianCoordinates

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

abbrev flowOrbit {c : Y} (hc : H.CompleteOnLevel c) (p : H.level c) : Y → H.level c := fun s => (H.flowAction hc).vadd s p

theorem flowOrbit_smooth {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) :
    letI := D.chartedSpace
    ContMDiff IY IY ∞ (H.flowOrbit hc p) := by
  letI := D.chartedSpace
  letI := D.isManifold
  exact (H.flowAction_smooth hc D).comp (contMDiff_id.prodMk contMDiff_const)

theorem flowOrbit_origin_push {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) (i : Fin n) :
    letI := D.chartedSpace
    let g := H.flowOrbit hc p
    let A := mfderiv IY IM (Subtype.val : H.level c → M) p
    A (mfderiv IY IY g 0 (Pi.single i (1:ℝ))) = (H.field i).atPoint p.val := by
  classical
  letI := D.chartedSpace
  letI := D.isManifold
  let g := H.flowOrbit hc p
  let A := mfderiv IY IM (Subtype.val : H.level c → M) p
  let B : Y →L[ℝ] Y := mfderiv IY IY g 0
  let e : Y := Pi.single i 1
  let u := timeLine e
  have hu0 : u 0 = 0 := by simp [u]
  have hg0 : g 0 = p := (H.flowAction hc).zero_vadd p
  have hu (t : ℝ) : u t = Pi.single i t := by
    funext j
    by_cases hj : j=i
    · subst j; simp [u,e]
    · simp [u,e,Pi.single_eq_of_ne hj]
  have hEq : Subtype.val ∘ g ∘ u = (fun t => H.clock i t p.val) := by
    funext t
    change (g (u t)).val = _
    rw [hu]
    exact congrArg Subtype.val (H.flowAction_single hc i t p)
  have hU : HasMFDerivAt IR IY u 0 u := u.hasFDerivAt.hasMFDerivAt
  have hB : HasMFDerivAt IY IY g (u 0) B := by
    rw [hu0]
    exact ((H.flowOrbit_smooth hc D p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hA : HasMFDerivAt IY IM (Subtype.val : H.level c → M) ((g ∘ u) 0) A := by
    change HasMFDerivAt IY IM (Subtype.val : H.level c → M) (g (u 0)) A
    rw [hu0,hg0]
    exact (D.inclusion_contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hh : HasMFDerivAt IR IM (Subtype.val ∘ g ∘ u) 0 (A.comp (B.comp u)) :=
    hA.comp 0 (hB.comp 0 hU)
  rw [hEq] at hh
  have hO := H.clock_ode i p.val (H.clock_complete hc i p ▸ mem_univ 0)
  have heq := hh.mfderiv.symm.trans hO.mfderiv
  have hev := DFunLike.congr_fun heq (1:ℝ)
  change A (B (u 1)) = timeLine (D := E) ((H.field i).atPoint (H.clock i 0 p.val)) 1 at hev
  change A (B (Pi.single i (1:ℝ))) = (show E from (H.field i).atPoint p.val)
  calc
    _ = (show E from (H.field i).atPoint (H.clock i 0 p.val)) := by
      rw [hu,timeLine_apply,one_smul] at hev
      exact hev
    _ = _ := congrArg (fun x => (show E from (H.field i).atPoint x)) (H.clock_zero i p.val)


/-- Rank of the actual orbit map, derived from the actual Hamiltonian
tangent span and the genuine immersion of the original level. -/
theorem flowOrbit_origin_surjective {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := D.chartedSpace
    Surjective (mfderiv IY IY (H.flowOrbit hc p) 0) := by
  letI := D.chartedSpace
  letI := D.isManifold
  let A := mfderiv IY IM (Subtype.val : H.level c → M) p
  let B := mfderiv IY IY (H.flowOrbit hc p) 0
  have hY : Module.finrank ℝ Y = n := by simp
  have hD : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    rw [hdim,hY,two_mul]
  have hS := (actualJointIntegral_kernel_span_isotropic H.form H.f (fun i => (H.hamiltonian i).1)
    p.val hdim (hreg p) (fun i j => H.involution p.val i j)).1
  have hK := D.inclusion_range_eq_joint_kernel
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) hreg hD p
  have hS' : Submodule.span ℝ (range (fun i => actualJointHamiltonianVector H.form (H.f i) p.val))
      ≤ (A.comp B).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    exact (H.flowOrbit_origin_push hc D p i).trans (H.field_original i p.val)
  intro u
  have hAU : A u ∈ A.range := ⟨u,rfl⟩
  rw [hK,←hS] at hAU
  obtain ⟨v,hv⟩ := hS' hAU
  exact ⟨v,D.inclusion_mfderiv_injective p hv⟩

theorem flowOrbit_origin_localDiffeo {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := D.chartedSpace
    IsLocalDiffeomorphAt IY IY ∞ (H.flowOrbit hc p) 0 := by
  letI := D.chartedSpace
  letI := D.isManifold
  let g := H.flowOrbit hc p
  let B : Y →L[ℝ] Y := mfderiv IY IY g 0
  have hBsurj : Surjective B := H.flowOrbit_origin_surjective hc D hdim hreg p
  have hBinj : Injective B := LinearMap.injective_iff_surjective.mpr hBsurj
  let e : Y ≃L[ℝ] Y := (LinearEquiv.ofBijective B.toLinearMap ⟨hBinj,hBsurj⟩).toContinuousLinearEquiv
  have hB : B.IsInvertible := ⟨e,rfl⟩
  let C := extChartAt IY (g 0)
  have hC : (mfderiv IY IY C (g 0)).IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)
  have hg := H.flowOrbit_smooth hc D p
  apply real_manifold_localDiffeomorph_from_chart g isOpen_univ hg.contMDiffOn (mem_univ (0:Y))
  rw [extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_symm,PartialEquiv.refl_coe,Function.comp_id, id_eq]
  rw [←mfderiv_eq_fderiv, mfderiv_comp 0
    ((contMDiffAt_extChartAt (I := IY) (n := ∞) (x := g 0)).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))]
  exact hC.comp hB

/-- Each actual orbit contains a genuine neighborhood of its origin. -/
theorem flowOrbit_mem_nhds {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    range (H.flowOrbit hc p) ∈ 𝓝 p := by
  letI := D.chartedSpace
  letI := D.isManifold
  obtain ⟨φ,h0,hEq⟩ := H.flowOrbit_origin_localDiffeo hc D hdim hreg p
  have hz : H.flowOrbit hc p 0 = p := (H.flowAction hc).zero_vadd p
  have hp : p ∈ φ.target := by
    rw [←hz,hEq h0]
    exact φ.toPartialEquiv.map_source h0
  refine Filter.mem_of_superset (φ.open_target.mem_nhds hp) (fun x hx => ?_)
  refine ⟨φ.symm x,?_⟩
  exact (hEq (φ.toPartialEquiv.map_target hx)).trans (φ.toPartialEquiv.right_inv hx)

theorem flowOrbit_isOpen {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    IsOpen (range (H.flowOrbit hc p)) := by
  let hA := H.flowAction hc
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨s,rfl⟩
  change range (H.flowOrbit hc p) ∈ 𝓝 (hA.vadd s p)
  refine Filter.mem_of_superset (H.flowOrbit_mem_nhds hc D hdim hreg (hA.vadd s p)) ?_
  rintro x ⟨t,rfl⟩
  exact ⟨t+s,hA.add_vadd t s p⟩

/-- Homogeneity on the literal connected components of the original
regular level with the inherited topology. The product identification
with a Euclidean factor and a torus is a further period-lattice step. -/
theorem flowOrbit_eq_connectedComponent {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    range (H.flowOrbit hc p) = connectedComponent p := by
  letI := D.chartedSpace
  letI := D.isManifold
  let hA := H.flowAction hc
  have hp : p ∈ range (H.flowOrbit hc p) := ⟨0,hA.zero_vadd p⟩
  have ho : IsOpen (range (H.flowOrbit hc p)) := H.flowOrbit_isOpen hc D hdim hreg p
  have hco : IsOpen (range (H.flowOrbit hc p))ᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    refine Filter.mem_of_superset (H.flowOrbit_mem_nhds hc D hdim hreg q) ?_
    rintro x ⟨t,rfl⟩ hx
    obtain ⟨s,hs⟩ := hx
    apply hq
    refine ⟨(-t)+s,?_⟩
    change hA.vadd s p = hA.vadd t q at hs
    change hA.vadd ((-t)+s) p = q
    calc
      _ = hA.vadd (-t) (hA.vadd s p) := hA.add_vadd (-t) s p
      _ = hA.vadd (-t) (hA.vadd t q) := congrArg (hA.vadd (-t)) hs
      _ = hA.vadd ((-t)+t) q := (hA.add_vadd (-t) t q).symm
      _ = hA.vadd 0 q := congrArg (fun v : Y => hA.vadd v q) (neg_add_cancel t)
      _ = q := hA.zero_vadd q
  have hC : IsClopen (range (H.flowOrbit hc p)) := ⟨isOpen_compl_iff.mp hco,ho⟩
  have hP : IsPreconnected (range (H.flowOrbit hc p)) :=
    isPreconnected_range (H.flowOrbit_smooth hc D p).continuous
  exact Subset.antisymm (hP.subset_connectedComponent hp)
    (isPreconnected_connectedComponent.subset_isClopen hC ⟨p,mem_connectedComponent,hp⟩)

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.flowOrbit_origin_push
#print axioms ActualJointHamiltonianData.flowOrbit_origin_surjective
#print axioms ActualJointHamiltonianData.flowOrbit_origin_localDiffeo
#print axioms ActualJointHamiltonianData.flowOrbit_eq_connectedComponent
end CannasHarness.Smooth.Ch18JointRegular
