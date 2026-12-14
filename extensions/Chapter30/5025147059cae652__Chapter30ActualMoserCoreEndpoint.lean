import CannasHarness.Chapter30ActualMoserBandDataRestriction

/-! Unit physical mask restriction of the actual complete flow.
The actual signed +1/−1 dynamics give inverse smooth maps on
one and the same original core. No form transport is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch27NativeCompactFlow
variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "VM" => (F×ℝ)
local notation "VS" => (ℝ×VM)
local notation "IP" => 𝓘(ℝ,F)
local notation "IJ" => 𝓘(ℝ,VM)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,VS)
local notation "IT" => ModelWithCorners.prod IR IJ
local notation:max "Clock(" a ")" => BookNativeMomentClock a
local notation:max "Band(" a ")" => P×Clock(a)
local notation:max "Space(" a ")" => ℝ×Band(a)
local notation:max "Core(" a ")" => Band(a/4)
variable {r : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Data" => ActualNativeClockMoserData r act

def actualNativeMoserCoreIncl (B : Data) : Core(r)→Band(r) :=
  actualNativeNarrowBandIncl (show r/4≤r from by linarith [B.positive])

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P] in
theorem actual_native_moser_core_incl_smooth (B : Data) :
    ContMDiff IJ IJ ∞ (actualNativeMoserCoreIncl B) :=
  actual_native_narrow_band_incl_smooth (F:=F) _

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P] in
theorem actual_native_moser_core_incl_injective (B : Data) : Injective (actualNativeMoserCoreIncl B) := by
  intro x y h
  exact Prod.ext (congrArg (Prod.fst:Band(r)→P) h) (Subtype.ext (congrArg (fun z : Band(r)=>z.2.val) h))

/-- The literal core output uses t from the initial point because the
actual physical-clock proof identifies it with the output t. -/
def actualNativePhysicalMoserCoreTrajectory (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (x : ℝ×Core(r)) : Core(r) :=
  ((Φ.complete.eval (((0:ℝ),actualNativeMoserCoreIncl B x.2),x.1)).2.1,x.2.2)

def actualNativePhysicalMoserCoreReverse (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (x : Core(r)) : Core(r) :=
  ((Φ.complete.eval (((1:ℝ),actualNativeMoserCoreIncl B x),-1)).2.1,x.2)

theorem actual_native_moser_core_trajectory_incl (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (s : ℝ) (x : Core(r)) :
    actualNativeMoserCoreIncl B (actualNativePhysicalMoserCoreTrajectory B Φ (s,x))=
      (Φ.complete.eval (((0:ℝ),actualNativeMoserCoreIncl B x),s)).2 :=
  Prod.ext rfl (Subtype.ext (Φ.physicalConstant (0,actualNativeMoserCoreIncl B x) s).symm)

theorem actual_native_moser_core_reverse_incl (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (x : Core(r)) :
    actualNativeMoserCoreIncl B (actualNativePhysicalMoserCoreReverse B Φ x)=
      (Φ.complete.eval (((1:ℝ),actualNativeMoserCoreIncl B x),-1)).2 :=
  Prod.ext rfl (Subtype.ext (Φ.physicalConstant (1,actualNativeMoserCoreIncl B x) (-1)).symm)

theorem actual_native_moser_core_trajectory_smooth (B : Data) (Φ : ActualNativePhysicalMoserFlow B) :
    ContMDiff IT IJ ∞ (actualNativePhysicalMoserCoreTrajectory B Φ) := by
  let e (z : ℝ×Core(r)) : Space(r) := (0,actualNativeMoserCoreIncl B z.2)
  have he : ContMDiff IT IS ∞ e := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact contMDiff_const.prodMk ((actual_native_moser_core_incl_smooth B).comp contMDiff_snd)
  have hE : ContMDiff IT IS ∞ (fun z : ℝ×Core(r)=>Φ.complete.eval (e z,z.1)) :=
    Φ.smooth.comp (he.prodMk contMDiff_fst)
  have hp : ContMDiff IS IP ∞ (fun z : Space(r)=>z.2.1) := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact (actual_native_stock_clock_first_smooth (F:=F) (P:=P) r).comp contMDiff_snd
  have hc : ContMDiff IJ IR ∞ (Prod.snd : Core(r)→Clock(r/4)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hf : ContMDiff IT IP ∞ (fun z : ℝ×Core(r)=>(Φ.complete.eval (e z,z.1)).2.1) := hp.comp hE
  have hg : ContMDiff IT IR ∞ (fun z : ℝ×Core(r)=>z.2.2) := hc.comp contMDiff_snd
  change ContMDiff IT IJ ∞ (fun z : ℝ×Core(r)=>((Φ.complete.eval (e z,z.1)).2.1,z.2.2))
  have hj := hf.prodMk hg
  simp only [modelWithCornersSelf_prod (E:=F) (F:=ℝ)] at hj ⊢
  exact hj

theorem actual_native_moser_core_trajectory_zero (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (x : Core(r)) : actualNativePhysicalMoserCoreTrajectory B Φ (0,x)=x := by
  apply actual_native_moser_core_incl_injective B
  rw [actual_native_moser_core_trajectory_incl,Φ.complete.zero]

theorem actual_native_moser_core_reverse_smooth (B : Data) (Φ : ActualNativePhysicalMoserFlow B) :
    ContMDiff IJ IJ ∞ (actualNativePhysicalMoserCoreReverse B Φ) := by
  let e (z : Core(r)) : Space(r) := (1,actualNativeMoserCoreIncl B z)
  have he : ContMDiff IJ IS ∞ e := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact contMDiff_const.prodMk (actual_native_moser_core_incl_smooth B)
  have hE : ContMDiff IJ IS ∞ (fun z : Core(r)=>Φ.complete.eval (e z,-1)) :=
    Φ.smooth.comp (he.prodMk contMDiff_const)
  have hp : ContMDiff IS IP ∞ (fun z : Space(r)=>z.2.1) := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact (actual_native_stock_clock_first_smooth (F:=F) (P:=P) r).comp contMDiff_snd
  have hc : ContMDiff IJ IR ∞ (Prod.snd : Core(r)→Clock(r/4)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hf := hp.comp hE
  change ContMDiff IJ IJ ∞ (fun z : Core(r)=>((Φ.complete.eval (e z,-1)).2.1,z.2))
  have hj := hf.prodMk hc
  simp only [modelWithCornersSelf_prod (E:=F) (F:=ℝ)] at hj ⊢
  exact hj

/-- The original signed complete trajectories at times +1 and −1
are genuine inverse diffeomorphisms on the identical core domain. -/
def actualNativePhysicalMoserCoreEndpoint [T2Space P] (B : Data) (Φ : ActualNativePhysicalMoserFlow B) :
    Diffeomorph IJ IJ (Core(r)) (Core(r)) ∞ := by
  let f (x : Core(r)) := actualNativePhysicalMoserCoreTrajectory B Φ (1,x)
  let g := actualNativePhysicalMoserCoreReverse B Φ
  let J := actualNativeMoserCoreIncl B
  have hSmall (x : Core(r)) : |(J x).2.val|≤r/4 :=
    (abs_lt.mpr x.2.property).le
  have hA (x : Core(r)) : Φ.complete.eval (((0:ℝ),J x),1)=(1,J (f x)) := by
    refine Prod.ext ?_ (actual_native_moser_core_trajectory_incl B Φ 1 x).symm
    have h := Φ.parameterTranslation (0,J x) 1 (hSmall x)
      (by norm_num [mem_Ioo]) (by norm_num [mem_Ioo])
    simpa using h
  have hB (x : Core(r)) : Φ.complete.eval (((1:ℝ),J x),-1)=(0,J (g x)) := by
    refine Prod.ext ?_ (actual_native_moser_core_reverse_incl B Φ x).symm
    have h := Φ.parameterTranslation (1,J x) (-1) (hSmall x)
      (by norm_num [mem_Ioo]) (by norm_num [mem_Ioo])
    simpa using h
  refine ⟨⟨f,g,?_,?_⟩,(actual_native_moser_core_trajectory_smooth B Φ).comp
    (contMDiff_const.prodMk contMDiff_id),actual_native_moser_core_reverse_smooth B Φ⟩
  · intro x
    apply actual_native_moser_core_incl_injective B
    have he := Φ.complete.time_add ((0:ℝ),J x) (-1) 1
    rw [show (-1:ℝ)+1=0 from by norm_num,Φ.complete.zero,hA x] at he
    exact (actual_native_moser_core_reverse_incl B Φ (f x)).trans (congrArg Prod.snd he).symm
  · intro x
    apply actual_native_moser_core_incl_injective B
    have he := Φ.complete.time_add ((1:ℝ),J x) 1 (-1)
    rw [show (1:ℝ)+(-1)=0 from by norm_num,Φ.complete.zero,hB x] at he
    exact (actual_native_moser_core_trajectory_incl B Φ 1 (g x)).trans (congrArg Prod.snd he).symm

theorem actual_native_moser_core_trajectory_phase (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (g : Circle) (s : ℝ) (x : Core(r)) :
    actualNativePhysicalMoserCoreTrajectory B Φ (s,(actualNativeStockClockAction act (r/4)).action g x)=
      (actualNativeStockClockAction act (r/4)).action g (actualNativePhysicalMoserCoreTrajectory B Φ (s,x)) := by
  let J := actualNativeMoserCoreIncl B
  have he : J ((actualNativeStockClockAction act (r/4)).action g x)=
      (actualNativeStockClockAction act r).action g (J x) :=
    congrFun (actual_native_narrow_band_stock_action_commutes _ act g) x
  refine Prod.ext ?_ rfl
  change (Φ.complete.eval (((0:ℝ),J ((actualNativeStockClockAction act (r/4)).action g x)),s)).2.1=
    act.action g (Φ.complete.eval (((0:ℝ),J x),s)).2.1
  rw [he]
  exact congrArg (fun z : Space(r)=>z.2.1) (Φ.phaseEquivariant g (0,J x) s)

theorem actual_native_moser_core_trajectory_reference (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (p : P) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ∀ (ha : 0<r/4),
      actualNativePhysicalMoserCoreTrajectory B Φ (s,p,bookNativeBandZero (r/4) ha)=
        (p,bookNativeBandZero (r/4) ha) := by
  intro ha
  let x : Core(r) := (p,bookNativeBandZero (r/4) ha)
  have he : actualNativeMoserCoreIncl B x=(p,bookNativeBandZero r B.positive) :=
    Prod.ext rfl (Subtype.ext rfl)
  refine Prod.ext ?_ rfl
  change (Φ.complete.eval (((0:ℝ),actualNativeMoserCoreIncl B x),s)).2.1=p
  rw [he,Φ.referenceFixed p s hs]

#print axioms actual_native_moser_core_trajectory_smooth
#print axioms actualNativePhysicalMoserCoreEndpoint
#print axioms actual_native_moser_core_trajectory_phase
#print axioms actual_native_moser_core_trajectory_reference
end CannasHarness.Smooth.Ch30ActualFullSignedBand
