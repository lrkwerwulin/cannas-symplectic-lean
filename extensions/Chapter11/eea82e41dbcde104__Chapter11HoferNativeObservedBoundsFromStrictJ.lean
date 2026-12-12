import CannasHarness.Chapter11HoferNativeBundleEvaluations
import CannasHarness.Chapter11HoferNativeCompactDirectionCoercivity

/-! Explicit compact observation/coercivity bounds from a genuine
strictly positive continuous linear contact J. The given CR
equation identifies the observed angular horizontal velocity with
J of the true horizontal longitudinal velocity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5400000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Manifold Bundle
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch27NativeCompactFlow
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [CompactSpace M] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => ModelWithCorners.prod IE IR
local notation "TB" => TangentBundle IE M
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- Actual homogeneity of a native contact covector in its fiber. -/
theorem native_horizontal_covector_value_smul (α : Form E M 1) (p : M) (a : ℝ) (v : E) :
    nativeHorizontalCovectorValue α (⟨p,a • v⟩ : TB)=a*nativeHorizontalCovectorValue α ⟨p,v⟩ := by
  let B : E [⋀^Fin 1]→L[ℝ]ℝ := α p
  change B (![a • v] : Fin 1→E)=a*B ![v]
  have he : (![a • v] : Fin 1→E)=(fun i=>(fun _ : Fin 1=>a) i • (![v] : Fin 1→E) i) := by
    funext i
    fin_cases i
    rfl
  rw [he,B.map_smul_univ]
  simp [smul_eq_mul]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- Actual simultaneous fiber scaling of the two horizontal
vectors in the positive contact quadratic. -/
theorem native_horizontal_J_quadratic_smul
    (α : Form E M 1) (J : M→E→L[ℝ]E) (p : M) (a : ℝ) (v : E) :
    nativeHorizontalJQuadratic α J (⟨p,a • v⟩ : TB)=a^2*nativeHorizontalJQuadratic α J ⟨p,v⟩ := by
  let B : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α p
  change B (![a • v,J p (a • v)] : Fin 2→E)=a^2*B ![v,J p v]
  rw [(J p).map_smul]
  have he : (![a • v,a • J p v] : Fin 2→E)=(fun i=>(fun _ : Fin 2=>a) i • (![v,J p v] : Fin 2→E) i) := by
    funext i
    fin_cases i <;> rfl
  rw [he,B.map_smul_univ]
  simp [smul_eq_mul,pow_two]

def nativeObservedFlowJVectorNorm (R : SmoothVectorField E M) (Φ : ActualNativeCompleteFlow R)
    (j : M→V) (J : M→E→L[ℝ]E) (L : ℝ) (z : TB×ℝ) : ℝ :=
  nativeObservedFlowVectorNorm R Φ j L ((⟨z.1.proj,J z.1.proj z.1.2⟩ : TB),z.2)

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
theorem native_observed_flow_J_vector_norm_continuous
    (R : SmoothVectorField E M) (Φ : ActualNativeCompleteFlow R) (hΦ : ContMDiff IT IE ∞ Φ.eval)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (J : M→E→L[ℝ]E)
    (hJ : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB))) (L : ℝ) :
    Continuous (nativeObservedFlowJVectorNorm R Φ j J L) :=
  (native_observed_flow_vector_norm_continuous R Φ hΦ j hj L).comp
    ((hJ.comp continuous_fst).prodMk continuous_snd)

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
theorem native_observed_flow_J_vector_norm_smul
    (R : SmoothVectorField E M) (Φ : ActualNativeCompleteFlow R)
    (j : M→V) (J : M→E→L[ℝ]E) (L : ℝ) (p : M) (a : ℝ) (ha : 0≤a) (v : E) (t : ℝ) :
    nativeObservedFlowJVectorNorm R Φ j J L ((⟨p,a • v⟩ : TB),t) =
      a*nativeObservedFlowJVectorNorm R Φ j J L ((⟨p,v⟩ : TB),t) := by
  let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (p,-L*t)
  change ‖D (J p (a • v),0)‖=a*‖D (J p v,0)‖
  rw [(J p).map_smul,show (a • J p v,(0:ℝ))=a • ((J p v,0):E×ℝ) by ext <;> simp,
    D.map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]

/-- Derive the actual observation bounds used in the verified
inverse-flow return theorem. No pointwise jet bound, positive
orbit, or assigned observation norm inequality is a premise. -/
theorem native_observed_reeb_end_bounds_of_compact_strict_J
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (hJPos : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeHalfStripCRMap α R (fun p v=>J p v))
    (Φ : ActualNativeCompleteFlow R) (hΦ : ContMDiff IT IE ∞ Φ.eval)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) :
    NativeObservedReebEndBounds α R (fun p v=>J p v) F.u Φ j := by
  intro L _
  let A := nativeHorizontalCovectorValue α
  let Q := nativeHorizontalJQuadratic α J
  let N := nativeObservedFlowJVectorNorm R Φ j J L
  have hS : ∀ (p : M) (v : E),A ⟨p,v⟩=0→v≠0→0<Q ⟨p,v⟩ := hJPos
  obtain ⟨C₀,hC₀,hB₀⟩ := native_compact_horizontal_homogeneous_coercivity A Q N
    (native_horizontal_covector_value_continuous α hα) (native_horizontal_J_quadratic_continuous α hα J hJC)
    (native_observed_flow_J_vector_norm_continuous R Φ hΦ j hj J hJC L)
    (native_horizontal_covector_value_smul α) (native_horizontal_J_quadratic_smul α J)
    (native_observed_flow_J_vector_norm_smul R Φ j J L) hS
  let RR := fun z : M×ℝ=>
    nativeObservedFlowVectorNorm R Φ j L ((⟨z.1,R.atPoint z.1⟩ : TB),z.2)
  have hRRC : Continuous RR :=
    (native_observed_flow_vector_norm_continuous R Φ hΦ j hj L).comp
      ((R.smooth.continuous.comp continuous_fst).prodMk continuous_snd)
  have hRRK : IsCompact ((univ : Set M)×ˢ Icc (0:ℝ) 1) := isCompact_univ.prod isCompact_Icc
  obtain ⟨C₁,hC₁⟩ := (hRRK.image hRRC).bddAbove
  let C := max C₀ C₁
  have hC : 0≤C := hC₀.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro s hs t ht
  let z : P := (s,t)
  let p := F.u z
  let v : E := reebProjection α R p (mfderiv IP IE F.u z domainS)
  let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (p,-L*t)
  have hz : z∈hoferOpenHalfPlane := ⟨hs,mem_univ _⟩
  have hV : A ⟨p,v⟩=0 := reebProjection_in_contact_plane α R hR p (mfderiv IP IE F.u z domainS)
  have hX : native_half_angular_contact_error α R F.u s t=J p v := (F.equations z hz).horizontal_t
  have hQ : Q (⟨p,v⟩ : TB)=nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u z := rfl
  have hW := hB₀ p v hV t ht
  change ‖D (J p v,0)‖≤C₀*Real.sqrt (Q ⟨p,v⟩) at hW
  change ‖D (native_half_angular_contact_error α R F.u s t,0)‖≤
      C*Real.sqrt (nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u z) ∧
      ‖D ((show E from R.atPoint p),0)‖≤C
  constructor
  · rw [hX,←hQ]
    exact hW.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · exact (hC₁ (show RR (p,t)∈RR '' ((univ:Set M)×ˢ Icc (0:ℝ) 1) from
      ⟨(p,t),⟨mem_univ p,ht⟩,rfl⟩)).trans (le_max_right _ _)

#print axioms native_horizontal_covector_value_smul
#print axioms native_horizontal_J_quadratic_smul
#print axioms native_observed_flow_J_vector_norm_continuous
#print axioms native_observed_reeb_end_bounds_of_compact_strict_J
end CannasHarness.Smooth.Ch11HoferEnergy
