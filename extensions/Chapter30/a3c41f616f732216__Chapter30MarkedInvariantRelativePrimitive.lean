import CannasHarness.Chapter30MarkedRadialSignedIdentity

/-! Actual compact-split-invariant relative primitive on the full
unit-clock core of an arbitrary open comparison window. It is the
limit of genuine equal meshes. Both the value and the full ambient
Fréchet derivative vanish on the entire marked zero section. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped ContDiff Topology BigOperators

variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "X" => (E × N)
local notation "A₂" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => Icc (0 : ℝ) 1

def markedRadialPrimitive (B : X → A₂) : X → Cov :=
  jointMeshLimit (markedRadialIntegrand B)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem marked_core_singleton_strip {O : Set X} {p : X}
    (hp : p ∈ markedRadialCore O) : ({p} : Set X) ×ˢ I ⊆ markedRadialStrip O := by
  intro z hz
  have hz' : z.1 ∈ markedRadialCore O := by
    rw [Set.mem_singleton_iff.mp hz.1]
    exact hp
  exact markedRadialCore_strip O ⟨hz',hz.2⟩

private theorem map_mesh_average {F D : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (C : F →L[ℝ] D) (a : ℝ → F) (n : ℕ) :
    C (meshAverage a n) = meshAverage (fun t => C (a t)) n := by
  simp only [meshAverage,map_smul,map_sum]

private theorem mesh_average_eq_on_clock {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ → F} (h : EqOn a b I) {n : ℕ} (hn : 0 < n) :
    meshAverage a n = meshAverage b n := by
  unfold meshAverage
  congr 1
  exact Finset.sum_congr rfl (fun _ hi => h (actual_mesh_cell_left_mem hn (Finset.mem_range.1 hi)))

theorem markedRadialPrimitive_zero (B : X → A₂) (x : E) :
    markedRadialPrimitive B (x,0) = 0 := by
  change limUnder atTop (fun n : ℕ =>
    meshAverage (fun t => markedRadialIntegrand B ((x,0),t)) (n+1)) = _
  have hz : (fun n : ℕ => meshAverage (fun t => markedRadialIntegrand B ((x,0),t)) (n+1)) =
      fun _ => (0 : Cov) := by
    have hi (t : ℝ) : markedRadialIntegrand B ((x,0),t) = 0 := by
      have hv : markedVertical ((x,0) : X) = 0 := rfl
      rw [markedRadialIntegrand,hv,map_zero,ContinuousLinearMap.zero_comp]
    funext n
    simp only [meshAverage,hi,Finset.sum_const_zero,smul_zero]
  rw [hz]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Cov)) atTop (𝓝 0)).limUnder_eq

private theorem markedRadial_meshJet_continuous {O : Set X} (hO : IsOpen O) {B : X → A₂}
    (hB : ContDiffOn ℝ ∞ B O) :
    ContinuousOn (jointMeshSpatialDerivative (markedRadialIntegrand B)) (markedRadialStrip O) := by
  let F : X × ℝ → Cov := markedRadialIntegrand B
  let S : Set (X × ℝ) := markedRadialStrip O
  have hF : ContDiffOn ℝ ∞ F S := markedRadialIntegrand_smooth (O := O) (B := B) hB
  have hs : IsOpen S := markedRadialStrip_isOpen hO
  have hD : ContDiffOn ℝ 0 (jointMeshSpatialDerivative F) S :=
    local_mesh_spatial_contDiff (V := X) (E := Cov) (F := F) (T := S) hs hF (by simp)
  exact hD.continuousOn

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ N]

theorem markedRadialPrimitive_smoothOn {O : Set X} (hO : IsOpen O) {B : X → A₂}
    (hB : ContDiffOn ℝ ∞ B O) :
    ContDiffOn ℝ ∞ (markedRadialPrimitive B) (markedRadialCore O) :=
  local_mesh_limit_contDiffOn (V := X) (E := Cov) (F := markedRadialIntegrand B)
    (U := markedRadialCore O) (T := markedRadialStrip O)
    (markedRadialCore_isOpen hO) (markedRadialStrip_isOpen hO)
    (markedRadialCore_strip O) (markedRadialIntegrand_smooth (O := O) (B := B) hB)

theorem markedRadialPrimitive_hasFDerivAt {O : Set X} (hO : IsOpen O) {B : X → A₂}
    (hB : ContDiffOn ℝ ∞ B O) {p : X} (hp : p ∈ markedRadialCore O) :
    HasFDerivAt (markedRadialPrimitive B)
      (jointMeshLimit (jointMeshSpatialDerivative (markedRadialIntegrand B)) p) p :=
  local_mesh_limit_hasFDerivAt (V := X) (E := Cov) (F := markedRadialIntegrand B)
    (U := markedRadialCore O) (T := markedRadialStrip O)
    (markedRadialCore_isOpen hO) (markedRadialStrip_isOpen hO)
    (markedRadialCore_strip O)
    ((markedRadialIntegrand_smooth (O := O) (B := B) hB).differentiableOn (by simp))
    (markedRadial_meshJet_continuous hO hB) hp

theorem markedRadialPrimitive_exterior {O : Set X} (hO : IsOpen O) {B : X → A₂}
    (hB : ContDiffOn ℝ ∞ B O) (hc : ∀ q ∈ O, markedExteriorTwo B q = 0)
    (hz : ∀ x : E, (x, (0 : N)) ∈ O → B (x,0) = 0)
    {p : X} (hp : p ∈ markedRadialCore O) :
    markedExteriorOne (markedRadialPrimitive B) p = B p := by
  let F := markedRadialIntegrand B
  let D := jointMeshSpatialDerivative F
  have hD : ContinuousOn D (markedRadialStrip O) :=
    markedRadial_meshJet_continuous (O := O) (B := B) hO hB
  have hsub := marked_core_singleton_strip hp
  have hpoint := local_mesh_pointwise (V := X) (E := X →L[ℝ] Cov) (F := D)
    (T := markedRadialStrip O) hD hsub
  have hder := markedRadialPrimitive_hasFDerivAt hO hB hp
  ext w
  have hw : (![w 0,w 1] : Fin 2 → X) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← hw,markedExteriorOne_on_slots hder]
  let u := w 0
  let v := w 1
  let C := markedOneDerivativePair u v
  let A : X × ℝ → ℝ := fun z => markedRadialEndpoint B z.1 u v z.2
  have hmapped : Tendsto (fun n : ℕ => meshAverage (fun t => C (D (p,t))) (n+1)) atTop
      (𝓝 (C (jointMeshLimit D p))) := by
    have h : Tendsto (fun n : ℕ => C (meshAverage (fun t => D (p,t)) (n+1))) atTop
        (𝓝 (C (jointMeshLimit D p))) := (C.continuous.tendsto (jointMeshLimit D p)).comp hpoint
    have he : (fun n : ℕ => C (meshAverage (fun t => D (p,t)) (n+1))) =
        (fun n : ℕ => meshAverage (fun t => C (D (p,t))) (n+1)) :=
      funext fun n => map_mesh_average C (fun t => D (p,t)) (n+1)
    rwa [he] at h
  have hTime : Tendsto (fun n : ℕ => meshAverage (fun t => C (D (p,t))) (n+1)) atTop
      (𝓝 (A (p,1) - A (p,0))) := by
    have hD' : ContinuousOn (fun z => C (D z)) (({p} : Set X) ×ˢ I) :=
      C.continuous.comp_continuousOn (hD.mono hsub)
    have hder' (q : X) (hq : q ∈ ({p} : Set X)) (t : ℝ) (ht : t ∈ I) :
        HasDerivAt (fun s => A (q,s)) (C (D (q,t))) t := by
      have hqt : (q,t) ∈ markedRadialStrip O := hsub ⟨hq,ht⟩
      exact markedRadial_endpoint_has_signed_time_derivative hO hB hqt (hc _ hqt) u v
    exact (actual_equal_mesh_uniform_on_compact_parameters (isCompact_singleton (x := p))
      (F := A) (D := fun z => C (D z)) hD' hder').tendsto_at (Set.mem_singleton p)
  change C (jointMeshLimit D p) = B p ![u,v]
  have hzero : A (p,0) = 0 := by
    have ht : markedRadial (p,0) ∈ O := hp 0 (left_mem_Icc.mpr zero_le_one)
    have hz0 : (p.1, (0 : N)) ∈ O := by simpa [markedRadial] using ht
    simp [A,markedRadialEndpoint,markedRadial,hz _ hz0]
  have hone : A (p,1) = B p ![u,v] := by
    simp [A,markedRadialEndpoint,markedRadial]
  rw [tendsto_nhds_unique hmapped hTime,hzero,sub_zero,hone]

theorem markedRadialPrimitive_hasFDerivAt_zero {O : Set X} (hO : IsOpen O) {B : X → A₂}
    (hB : ContDiffOn ℝ ∞ B O) (x : E) (hx : (x, (0 : N)) ∈ O) (hzero : B (x,0) = 0) :
    HasFDerivAt (markedRadialPrimitive B) (0 : X →L[ℝ] Cov) (x,0) := by
  let p : X := (x,0)
  let F := markedRadialIntegrand B
  let D := jointMeshSpatialDerivative F
  have hp : p ∈ markedRadialCore O := (markedRadialCore_mark_iff O x).2 hx
  have hD : ContinuousOn D (markedRadialStrip O) :=
    markedRadial_meshJet_continuous (O := O) (B := B) hO hB
  have hpoint := local_mesh_pointwise (V := X) (E := X →L[ℝ] Cov) (F := D)
    (T := markedRadialStrip O) hD (marked_core_singleton_strip hp)
  have hD0 (t : ℝ) (ht : t ∈ I) : D (p,t) = 0 := by
    have hpt := hp t ht
    have hdf : DifferentiableAt ℝ F (p,t) :=
      (((markedRadialIntegrand_smooth hB) _ hpt).contDiffAt
        ((markedRadialStrip_isOpen hO).mem_nhds hpt)).differentiableAt (by simp)
    have hB' : DifferentiableAt ℝ B (markedRadial (p,t)) :=
      ((hB _ hpt).contDiffAt (hO.mem_nhds hpt)).differentiableAt (by simp)
    change jointMeshSpatialDerivative F (p,t) = 0
    rw [← (actual_spatial_slice_hasFDerivAt hdf).fderiv]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (fun y => markedRadialIntegrand B (y,t)) p u v = 0
    rw [markedRadial_spatial_slot_derivative hB']
    simp [p,markedRadial,hzero]
    apply ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2)
    rfl
  have hm : (fun n : ℕ => meshAverage (fun t => D (p,t)) (n+1)) = fun _ => 0 := by
    funext n
    rw [mesh_average_eq_on_clock (b := fun _ => 0) (fun t ht => hD0 t ht) (Nat.succ_pos n)]
    simp [meshAverage]
  rw [hm] at hpoint
  have hzD := tendsto_nhds_unique hpoint tendsto_const_nhds
  have hJ := markedRadialPrimitive_hasFDerivAt hO hB hp
  change HasFDerivAt (markedRadialPrimitive B) (jointMeshLimit D p) p at hJ
  rw [hzD] at hJ
  exact hJ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
theorem markedRadialPrimitive_split_invariant {G : Type*} [Group G]
    (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
    {O : Set X} {B : X → A₂} (hB : ContDiffOn ℝ ∞ B O)
    (hInvO : ∀ g : G, MapsTo (splitLinearRepresentation ρ η g) O O)
    (hInv : ∀ (g : G) (q : X), q ∈ O → ∀ u v : X,
      B (splitLinearRepresentation ρ η g q)
        ![splitLinearRepresentation ρ η g u,splitLinearRepresentation ρ η g v] = B q ![u,v])
    (g : G) {p : X} (hp : p ∈ markedRadialCore O) (v : X) :
    markedRadialPrimitive B (splitLinearRepresentation ρ η g p) (splitLinearRepresentation ρ η g v) =
      markedRadialPrimitive B p v := by
  let R := splitLinearRepresentation ρ η g
  let F := markedRadialIntegrand B
  have hFp (q : X) (hq : q ∈ markedRadialCore O) (w : X) :
      Tendsto (fun n : ℕ => meshAverage (fun t => F (q,t) w) (n+1)) atTop
        (𝓝 (markedRadialPrimitive B q w)) := by
    have ht := local_mesh_pointwise (V := X) (E := Cov) (F := F) (T := markedRadialStrip O)
      (markedRadialIntegrand_smooth (O := O) (B := B) hB).continuousOn
      (marked_core_singleton_strip hq)
    let C : Cov →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have h : Tendsto (fun n : ℕ => C (meshAverage (fun t => F (q,t)) (n+1))) atTop
        (𝓝 (markedRadialPrimitive B q w)) := (C.continuous.tendsto (jointMeshLimit F q)).comp ht
    have he : (fun n : ℕ => C (meshAverage (fun t => F (q,t)) (n+1))) =
        (fun n : ℕ => meshAverage (fun t => F (q,t) w) (n+1)) :=
      funext fun n => map_mesh_average C (fun t => F (q,t)) (n+1)
    rwa [he] at h
  have hp' := markedRadialCore_split_invariant ρ η O hInvO g hp
  have h' := hFp (R p) hp' (R v)
  have hmesh : (fun n : ℕ => meshAverage (fun t => F (R p,t) (R v)) (n+1)) =
      fun n : ℕ => meshAverage (fun t => F (p,t) v) (n+1) := by
    funext n
    apply mesh_average_eq_on_clock _ (Nat.succ_pos n)
    intro t ht
    change markedRadialIntegrand B (R p,t) (R v) = markedRadialIntegrand B (p,t) v
    rw [markedRadialIntegrand_apply,markedRadialIntegrand_apply]
    dsimp only [R]
    rw [markedRadial_split_commutes,markedVertical_split_commutes,markedRadialLinear_split_commutes]
    exact hInv g _ (hp t ht) _ _
  rw [hmesh] at h'
  exact tendsto_nhds_unique h' (hFp p hp v)

end Cannas.ActualCoisotropicAffine
