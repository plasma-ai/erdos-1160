/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
The tables and cocycles below are adapted from the Smallgroups Lean certificates.
-/
module

public import Erdos1160.Classes
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

/-!
# An order-32 lower bound from central extensions

Each model is a central extension by the cyclic group of order two. We pack the
parent tables from `Tables.lean` and write the cocycles from `RepsPart01.lean`
through `RepsPart04.lean` in hexadecimal. These files are part of the
[Smallgroups order-32 certificate](https://github.com/lixiang90/smallgroups/tree/ac10670581519957a3e3a7c8e1eae0ec44406954/Smallgroups/UsefulTheorems/Order32Certificate).
Lean checks the multiplication and cocycle laws and separates the models by a
multiset recording whether each element squares to the identity, its centralizer
size, and its number of square roots.
-/

@[expose] public section

namespace Erdos1160

private def tableProduct (code : ℕ) (a b : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (code >>> (4 * (16 * a.val + b.val)))

private def tableInverse (code : ℕ) (a : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (code >>> (4 * a.val))

private def tableLaws (mulCode invCode : ℕ) : Prop :=
  (∀ a b c : Fin 16,
    tableProduct mulCode (tableProduct mulCode a b) c =
      tableProduct mulCode a (tableProduct mulCode b c)) ∧
  (∀ a : Fin 16, tableProduct mulCode 0 a = a) ∧
  (∀ a : Fin 16, tableProduct mulCode (tableInverse invCode a) a = 0)

private instance (mulCode invCode : ℕ) : Decidable (tableLaws mulCode invCode) :=
  inferInstanceAs (Decidable
    ((∀ a b c : Fin 16,
      tableProduct mulCode (tableProduct mulCode a b) c =
        tableProduct mulCode a (tableProduct mulCode b c)) ∧
    (∀ a : Fin 16, tableProduct mulCode 0 a = a) ∧
    (∀ a : Fin 16, tableProduct mulCode (tableInverse invCode a) a = 0)))

private def cocycleValue (code : ℕ) (a b : Fin 16) : ZMod 2 :=
  if a = 0 ∨ b = 0 then 0 else
    if code.testBit ((a.val - 1) * 15 + (b.val - 1)) then 1 else 0

private def cocycleLaw (mulCode code : ℕ) : Prop :=
  ∀ a b c : Fin 16,
    cocycleValue code a b + cocycleValue code (tableProduct mulCode a b) c =
      cocycleValue code b c + cocycleValue code a (tableProduct mulCode b c)

private instance (mulCode code : ℕ) : Decidable (cocycleLaw mulCode code) :=
  @Nat.decidableForallFin _ _ fun _ =>
    @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
        inferInstanceAs (Decidable (_ = (_ : ZMod 2)))

private abbrev Extension := Fin 16 × ZMod 2

@[instance_reducible] private def extensionGroup (mulCode invCode code : ℕ) (laws : tableLaws mulCode invCode)
    (cocycle : cocycleLaw mulCode code) : Group Extension := by
  letI : Mul Extension := ⟨fun a b =>
    (tableProduct mulCode a.1 b.1, a.2 + b.2 + cocycleValue code a.1 b.1)⟩
  letI : One Extension := ⟨(0, 0)⟩
  letI : Inv Extension := ⟨fun a =>
    (tableInverse invCode a.1, -a.2 - cocycleValue code (tableInverse invCode a.1) a.1)⟩
  apply Group.ofLeftAxioms
  · intro a b c
    apply Prod.ext
    · exact laws.1 a.1 b.1 c.1
    · change a.2 + b.2 + cocycleValue code a.1 b.1 + c.2 +
          cocycleValue code (tableProduct mulCode a.1 b.1) c.1 =
        a.2 + (b.2 + c.2 + cocycleValue code b.1 c.1) +
          cocycleValue code a.1 (tableProduct mulCode b.1 c.1)
      calc
        _ = a.2 + b.2 + c.2 + (cocycleValue code a.1 b.1 +
            cocycleValue code (tableProduct mulCode a.1 b.1) c.1) := by abel
        _ = a.2 + b.2 + c.2 + (cocycleValue code b.1 c.1 +
            cocycleValue code a.1 (tableProduct mulCode b.1 c.1)) := by
          rw [cocycle a.1 b.1 c.1]
        _ = _ := by abel
  · intro a
    apply Prod.ext
    · exact laws.2.1 a.1
    · change 0 + a.2 + cocycleValue code 0 a.1 = a.2
      simp [cocycleValue]
  · intro a
    apply Prod.ext
    · exact laws.2.2 a.1
    · change -a.2 - cocycleValue code (tableInverse invCode a.1) a.1 + a.2 +
        cocycleValue code (tableInverse invCode a.1) a.1 = 0
      abel

private def elementProfile (G : Type) [Group G] [Fintype G] [DecidableEq G] (x : G) : ℕ :=
  (if x * x = 1 then 1 else 0) +
    2 * (Fintype.card {y : G // y * x = x * y} + 33 * Fintype.card {y : G // y * y = x})

private def groupProfile (G : Type) [Group G] [Fintype G] [DecidableEq G] : Multiset ℕ :=
  Finset.univ.val.map (elementProfile G)

private theorem elementProfile_map {G H : Type} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃* H) (x : G) : elementProfile H (e x) = elementProfile G x := by
  have hs : e x * e x = 1 ↔ x * x = 1 := by
    simp only [← map_mul, ← e.map_one, e.injective.eq_iff]
  have hc : Fintype.card {y : G // y * x = x * y} =
      Fintype.card {y : H // y * e x = e x * y} := by
    apply Fintype.card_congr (e.toEquiv.subtypeEquiv ?_)
    intro y
    change (y * x = x * y) ↔ (e y * e x = e x * e y)
    simp only [← map_mul, e.injective.eq_iff]
  have hr : Fintype.card {y : G // y * y = x} =
      Fintype.card {y : H // y * y = e x} := by
    apply Fintype.card_congr (e.toEquiv.subtypeEquiv ?_)
    intro y
    change (y * y = x) ↔ (e y * e y = e x)
    simp only [← map_mul, e.injective.eq_iff]
  simp only [elementProfile, hs, ← hc, ← hr]

private theorem groupProfile_eq_of_mulEquiv {G H : Type} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃* H) : groupProfile G = groupProfile H := by
  unfold groupProfile
  rw [← Multiset.map_univ_val_equiv e.toEquiv, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  exact (elementProfile_map e x).symm

private structure GroupModel where
  mulCode : ℕ
  invCode : ℕ
  cocycleCode : ℕ
  table : tableLaws mulCode invCode
  isCocycle : cocycleLaw mulCode cocycleCode

@[instance_reducible] private def GroupModel.group (model : GroupModel) : Group Extension :=
  extensionGroup model.mulCode model.invCode model.cocycleCode model.table model.isCocycle

private structure CertifiedModel where
  model : GroupModel
  profile : Multiset ℕ
  profile_eq : @groupProfile Extension model.group inferInstance inferInstance = profile

-- The numbering follows the Smallgroups certificate's order-16 parent labels.
-- Every hexadecimal digit stores one table entry, starting with the least significant digit.

section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def parent1Mul : ℕ :=
  0xeda98c76432b510fdac76943b51820feac9437b582061fed97482b6130e5fdac8632e51d0a9fc74bc97b548261f30eda74b618305fd2eac96351d20afc7e94b84b83065f2ea1dc973520a1fce94d7b86210e9fd7a48cb635b865f32e1dc0a974521fc0e9d7ba486310fd7ea4cb6983520fea4dcb98376521fedcba9876543210

private def parent1Inv : ℕ := 0x12567389bcd4aef0

private theorem parent1Laws : tableLaws parent1Mul parent1Inv := by
  decide +kernel

private def parent2Mul : ℕ :=
  0xa78435d12e0bc69f745d12a0bc6893fe8532e1bc0a967f4d4d2a0b768935f1ec31e0ac67984f5d2b521bc08967f34edadab768435f12e0c910c67934f5de2ab82b08965f34e1dca7eca987f5432d1b0606934f1de2acb785b865f32e1dc0a974c97f54e2d1ba086363f1de0acb7984529f4e2dcba0876531fedcba9876543210

private def parent2Inv : ℕ := 0x587bca2ed1f43960

private theorem parent2Laws : tableLaws parent2Mul parent2Inv := by
  decide +kernel

private def parent3Mul : ℕ :=
  0xa1e43567980bcd2f60b1d2345f789ace954e21bca0867f3d469a0b1de235f78c3780acd12e4f569b521bc08967f34eda1356780abcd2e4f9d4f769a0cb1e2358eba9865f4321dc072c0897f534ed1ba60d234f7689acb1e5b865f32e1dc0a974c97f54e2d1ba08637acd1e43f56980b28f32edcb0a976541fedcba9876543210

private def parent3Inv : ℕ := 0x5e6bca981df43270

private theorem parent3Laws : tableLaws parent3Mul parent3Inv := by
  decide +kernel

private def parent4Mul : ℕ :=
  0x46ea051d983bc72f13b6720a5fd894ce954e21bca0867f3da1943b67e205fd8c0d834c762eaf519b521bc08967f34eda6051d834bc72eaf97afd1943cb6e2058eba9865f4321dc072c0897f534ed1ba63720afd1894cb6e5b865f32e1dc0a974c97f54e2d1ba0863d4c76ea0f51983b28f32edcb0a976541fedcba9876543210

private def parent4Inv : ℕ := 0xb965fae21dc43870

private theorem parent4Laws : tableLaws parent4Mul parent4Inv := by
  decide +kernel

private def parent5Mul : ℕ :=
  0xa7e43c61980b5d2f74c61930b5d82afeeca987b543261f0d46930b1d82a5f7ec3180a5d72e4fc69bc97b548261f30eda63b1d80a5f72e4c9105d72a4fc6e93b89b48265f30e1dca78532e1fc0a9d7b460d2a4f76e93cb185b865f32e1dc0a974521fc0e9d7ba4863daf76e43cb1980522f0e9dcba4876531fedcba9876543210

private def parent5Inv : ℕ := 0x581bc39e67f4a2d0

private theorem parent5Laws : tableLaws parent5Mul parent5Inv := by
  decide +kernel

private def parent6Mul : ℕ :=
  0x3780ac612e4b5d9f145d7930fc682abeeca987b543261f0d062a4b1de935f78ca1e435d7980fc62bc97b548261f30edad3f7680acb12e45970c612a4b5de93f89b48265f30e1dca78532e1fc0a9d7b464d930f7682acb1e5b865f32e1dc0a974521fc0e9d7ba48636ab1de435f7980c22f0e9dcba4876531fedcba9876543210

private def parent6Inv : ℕ := 0xc81f539e67b4a2d0

private theorem parent6Laws : tableLaws parent6Mul parent6Inv := by
  decide +kernel

private def parent7Mul : ℕ :=
  0x3180acd72e4b569f60b1d9a45f7823ce950827fca4e61b3d069a4b1d8235f7eca7e43561980fcd2bc21b54e9d7f3086a13cd780ab562e4f9d4f76230cb1e9a588b32e65f0a91dc472c4e91b5308d7fa64d230f76e9acb185b865f32e1dc0a974597fc08261ba4ed37a561e43fcd980b2efa98dcb43276501fedcba9876543210

private def parent7Inv : ℕ := 0xcedf539876b4a210

private theorem parent7Laws : tableLaws parent7Mul parent7Inv := by
  decide +kernel

private def parent8Mul : ℕ :=
  0xa1e43cd7980b562f60b1d9a45f7823ce254e97fc30861bad46230b1de9a5f78c3780a5612e4fcd9bc21b54e9d7f3086a13cd780ab562e4f9d4f76230cb1e9a58eba9865f4321dc079c0821b5a4ed7f360d9a4f76823cb1e5b865f32e1dc0a974597fc08261ba4ed37a561e43fcd980b28f32edcb0a976541fedcba9876543210

private def parent8Inv : ℕ := 0x5e6bc3981df4a270

private theorem parent8Laws : tableLaws parent8Mul parent8Inv := by
  decide +kernel

private def parent9Mul : ℕ :=
  0x37e0ac61984b5d2fd4b769305f182ace254e97fc30861bad0d2a4b76e935f18ca18435d72e0fc69bc21b54e9d7f3086a7ac61843b5d2e0f960f1d2a4cb7e9358eba9865f4321dc079c0821b5a4ed7f3646930f1d82acb7e5b865f32e1dc0a974597fc08261ba4ed3135d7e0afc6984b28f32edcb0a976541fedcba9876543210

private def parent9Inv : ℕ := 0xc86f532e1db4a970

private theorem parent9Laws : tableLaws parent9Mul parent9Inv := by
  decide +kernel

private def parent10Mul : ℕ :=
  0x419a0567e23bcd8f10567234bcd89afe954e21bca0867f3da6e43b1d9805f72c07234cd189af56eb521bc08967f34eda63b1d80a5f72e4c974cd19a0f56e23b8eba9865f4321dc072c0897f534ed1ba63d80af762e4cb195b865f32e1dc0a974c97f54e2d1ba0863daf76e43cb1980528f32edcb0a976541fedcba9876543210

private def parent10Inv : ℕ := 0xbe65fa981dc43270

private theorem parent10Laws : tableLaws parent10Mul parent10Inv := by
  decide +kernel

private def parent11Mul : ℕ :=
  0x419a0567e23bcd8f70cd1234f5689abe250891bc34e67fada6e43b1d9805f72c07234cd189af56eb521bc08967f34edad3f7680acb12e459145679a0bcde23f88b32e65f0a91dc479c4e27f5a08d1b363d80af762e4cb195b865f32e1dc0a974c97f54e2d1ba08636ab1de435f7980c2efa98dcb43276501fedcba9876543210

private def parent11Inv : ℕ := 0xbed5fa9876c43210

private theorem parent11Laws : tableLaws parent11Mul parent11Inv := by
  decide +kernel

private def parent12Mul : ℕ :=
  0x472a05d1893bc6ef14c672a0f5d893be954e21bca0867f3dad843b762e05f19c01934c67e2af5d8b521bc08967f34eda6af1d843cb72e059705d1934bc6e2af8eba9865f4321dc072c0897f534ed1ba636e0af1d984cb725b865f32e1dc0a974c97f54e2d1ba0863d3b76e0a5f1984c28f32edcb0a976541fedcba9876543210

private def parent12Inv : ℕ := 0xb865fa2e1dc43970

private theorem parent12Laws : tableLaws parent12Mul parent12Inv := by
  decide +kernel

private def parent13Mul : ℕ :=
  0x72a4c61e93b5d8f145d7930fc682abe9c4827b530e61fada6e43b1d9805f72c419305d782afc6ebc97b548261f30edad3f7680acb12e45970c612a4b5de93f88b32e65f0a91dc47250e91fca48d7b363d80af762e4cb195b865f32e1dc0a974521fc0e9d7ba48636ab1de435f7980c2efa98dcb43276501fedcba9876543210

private def parent13Inv : ℕ := 0xf865b39e7dc4a210

private theorem parent13Laws : tableLaws parent13Mul parent13Inv := by
  decide +kernel

private def parent14Mul : ℕ :=
  0x123456789abcdef10567234bcd89afe250891bc34e67fad3680ab1d2e45f79c479a0cd1e23f568b521bc08967f34eda63b1d80a5f72e4c974cd19a0f56e23b88b32e65f0a91dc479c4e27f5a08d1b36ade43f76980cb125b865f32e1dc0a974c97f54e2d1ba0863daf76e43cb198052efa98dcb43276501fedcba9876543210

private def parent14Inv : ℕ := 0xfedcba9876543210

private theorem parent14Laws : tableLaws parent14Mul parent14Inv := by
  decide +kernel

-- Each cocycle uses the corresponding Smallgroups certificate's order-32 label.

private def cocycle1 : ℕ := 0x40018013006e13fc00b80b70bfe12dc6ff9fff097e3ffdfffffff

private theorem cocycle1Law : cocycleLaw parent1Mul cocycle1 := by
  decide +kernel

private def model1 : CertifiedModel where
  model := ⟨parent1Mul, parent1Inv, cocycle1, parent1Laws, cocycle1Law⟩
  profile := ([64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      64, 64, 64, 64, 196, 196, 196, 196, 196, 196, 196, 196,
      196, 196, 196, 196, 196, 196, 197, 197] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle2 : ℕ := 0x20fe701f63c6c78c000701fe03f07f20fe000063c6c78e0fe701f

private theorem cocycle2Law : cocycleLaw parent2Mul cocycle2 := by
  decide +kernel

private def model2 : CertifiedModel where
  model := ⟨parent2Mul, parent2Inv, cocycle2, parent2Laws, cocycle2Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      65, 65, 65, 65, 593, 593, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle3 : ℕ := 0x606118158dcb1b8000118123023030606000058dcb1b86061181

private theorem cocycle3Law : cocycleLaw parent2Mul cocycle3 := by
  decide +kernel

private def model3 : CertifiedModel where
  model := ⟨parent2Mul, parent2Inv, cocycle3, parent2Laws, cocycle3Law⟩
  profile := ([64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      328, 328, 328, 328, 329, 329, 329, 329] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle4 : ℕ := 0x26f8619e3b1a7634000619ec33d37c26f800003b1a76366f8619e

private theorem cocycle4Law : cocycleLaw parent2Mul cocycle4 := by
  decide +kernel

private def model4 : CertifiedModel where
  model := ⟨parent2Mul, parent2Inv, cocycle4, parent2Laws, cocycle4Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      328, 328, 328, 328, 329, 329, 329, 329] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle5 : ℕ := 0xd4529a85a6b8c3a7939a9ab03b166663158777d29bd38616754313

private theorem cocycle5Law : cocycleLaw parent3Mul cocycle5 := by
  decide +kernel

private def model5 : CertifiedModel where
  model := ⟨parent3Mul, parent3Inv, cocycle5, parent3Laws, cocycle5Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33,
      65, 65, 328, 328, 328, 328, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle6 : ℕ := 0x5ab8b57db25b64800066c5cd8b9b173628000db25b6485ab8b57

private theorem cocycle6Law : cocycleLaw parent3Mul cocycle6 := by
  decide +kernel

private def model6 : CertifiedModel where
  model := ⟨parent3Mul, parent3Inv, cocycle6, parent3Laws, cocycle6Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17,
      33, 33, 297, 297, 297, 297, 329, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle7 : ℕ := 0xd4082230db0a98c3139afc75f69dfd7423af77df2988e293dec844

private theorem cocycle7Law : cocycleLaw parent3Mul cocycle7 := by
  decide +kernel

private def model7 : CertifiedModel where
  model := ⟨parent3Mul, parent3Inv, cocycle7, parent3Laws, cocycle7Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17,
      33, 33, 296, 296, 296, 296, 329, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle8 : ℕ := 0xd56b50f63d36f4bbd39ae1f8cd878b40cfc777d915e49a45e9e42a

private theorem cocycle8Law : cocycleLaw parent3Mul cocycle8 := by
  decide +kernel

private def model8 : CertifiedModel where
  model := ⟨parent3Mul, parent3Inv, cocycle8, parent3Laws, cocycle8Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      33, 33, 296, 296, 296, 296, 329, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle9 : ℕ := 0xc6018ca33b46740000c6018c031806300000a33b46740c6018c

private theorem cocycle9Law : cocycleLaw parent3Mul cocycle9 := by
  decide +kernel

private def model9 : CertifiedModel where
  model := ⟨parent3Mul, parent3Inv, cocycle9, parent3Laws, cocycle9Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 65, 296, 296, 329, 593, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle10 : ℕ := 0x16f12de2c0fd81f800011ed23da47b48f68000c0fd81f96f12de2

private theorem cocycle10Law : cocycleLaw parent3Mul cocycle10 := by
  decide +kernel

private def model10 : CertifiedModel where
  model := ⟨parent3Mul, parent3Inv, cocycle10, parent3Laws, cocycle10Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 65, 296, 296, 329, 593, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle11 : ℕ := 0x56d8adb781ef03c0006aa5d54baa975528000781ef03c56d8adb

private theorem cocycle11Law : cocycleLaw parent3Mul cocycle11 := by
  decide +kernel

private def model11 : CertifiedModel where
  model := ⟨parent3Mul, parent3Inv, cocycle11, parent3Laws, cocycle11Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 297, 297, 328, 328, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle12 : ℕ := 0xb44059a026fac3208d6b08a83f242b030048a9ac27b28217694128

private theorem cocycle12Law : cocycleLaw parent4Mul cocycle12 := by
  decide +kernel

private def model12 : CertifiedModel where
  model := ⟨parent4Mul, parent4Inv, cocycle12, parent4Laws, cocycle12Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      64, 64, 329, 329, 329, 329, 592, 592] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle13 : ℕ := 0xcb99973ae4c0002b9323c732e68f1ccb9d72600015c991e3a3c7

private theorem cocycle13Law : cocycleLaw parent4Mul cocycle13 := by
  decide +kernel

private def model13 : CertifiedModel where
  model := ⟨parent4Mul, parent4Inv, cocycle13, parent4Laws, cocycle13Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 296, 296, 329, 329, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle14 : ℕ := 0x1228245cd8a00033628912048a2448122e6c500019b144890912

private theorem cocycle14Law : cocycleLaw parent4Mul cocycle14 := by
  decide +kernel

private def model14 : CertifiedModel where
  model := ⟨parent4Mul, parent4Inv, cocycle14, parent4Laws, cocycle14Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 65, 296, 296, 329, 329, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle15 : ℕ := 0xb45271847a226320be0981ba3bae0f4b1266c5fc27ab3353e0483a

private theorem cocycle15Law : cocycleLaw parent4Mul cocycle15 := by
  decide +kernel

private def model15 : CertifiedModel where
  model := ⟨parent4Mul, parent4Inv, cocycle15, parent4Laws, cocycle15Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32,
      33, 33, 296, 296, 329, 329, 592, 592] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle16 : ℕ := 0x0

private theorem cocycle16Law : cocycleLaw parent1Mul cocycle16 := by
  decide +kernel

private def model16 : CertifiedModel where
  model := ⟨parent1Mul, parent1Inv, cocycle16, parent1Laws, cocycle16Law⟩
  profile := ([64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 65, 65,
      328, 328, 328, 328, 328, 328, 329, 329] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle17 : ℕ := 0x16e6a5cf0095a3fb4242d99cc73967538ce00121b5bbfb6e30239e

private theorem cocycle17Law : cocycleLaw parent5Mul cocycle17 := by
  decide +kernel

private def model17 : CertifiedModel where
  model := ⟨parent5Mul, parent5Inv, cocycle17, parent5Laws, cocycle17Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33,
      328, 328, 328, 328, 328, 328, 329, 329] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle18 : ℕ := 0x14bec00050220566088c600500000440acc1fda2fb1801488c1fda

private theorem cocycle18Law : cocycleLaw parent7Mul cocycle18 := by
  decide +kernel

private def model18 : CertifiedModel where
  model := ⟨parent7Mul, parent7Inv, cocycle18, parent7Laws, cocycle18Law⟩
  profile := ([9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
      9, 9, 9, 9, 32, 32, 32, 32, 32, 32, 32, 32,
      164, 164, 164, 164, 164, 164, 197, 1253] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle19 : ℕ := 0x165d4dc740220566088c3c74b8e375864f49fda2fb180166b4c3ab

private theorem cocycle19Law : cocycleLaw parent7Mul cocycle19 := by
  decide +kernel

private def model19 : CertifiedModel where
  model := ⟨parent7Mul, parent7Inv, cocycle19, parent7Laws, cocycle19Law⟩
  profile := ([8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9,
      9, 9, 9, 9, 32, 32, 32, 32, 32, 32, 32, 32,
      164, 164, 164, 164, 164, 164, 725, 725] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle20 : ℕ := 0x1531db1e60220566088c51e663c6c3cd23d9fda2fb1801507dae39

private theorem cocycle20Law : cocycleLaw parent7Mul cocycle20 := by
  decide +kernel

private def model20 : CertifiedModel where
  model := ⟨parent7Mul, parent7Inv, cocycle20, parent7Laws, cocycle20Law⟩
  profile := ([8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
      8, 8, 8, 8, 32, 32, 32, 32, 32, 32, 32, 32,
      164, 164, 164, 164, 164, 164, 197, 1253] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle21 : ℕ := 0x0

private theorem cocycle21Law : cocycleLaw parent2Mul cocycle21 := by
  decide +kernel

private def model21 : CertifiedModel where
  model := ⟨parent2Mul, parent2Inv, cocycle21, parent2Laws, cocycle21Law⟩
  profile := ([64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      65, 65, 65, 65, 593, 593, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle22 : ℕ := 0x0

private theorem cocycle22Law : cocycleLaw parent3Mul cocycle22 := by
  decide +kernel

private def model22 : CertifiedModel where
  model := ⟨parent3Mul, parent3Inv, cocycle22, parent3Laws, cocycle22Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33,
      65, 65, 65, 65, 65, 593, 593, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle23 : ℕ := 0x0

private theorem cocycle23Law : cocycleLaw parent4Mul cocycle23 := by
  decide +kernel

private def model23 : CertifiedModel where
  model := ⟨parent4Mul, parent4Inv, cocycle23, parent4Laws, cocycle23Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      65, 65, 65, 65, 65, 593, 593, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle24 : ℕ := 0x156ac747db2400036c9474755aaab563a3ed920001b64a3a3aad5

private theorem cocycle24Law : cocycleLaw parent10Mul cocycle24 := by
  decide +kernel

private def model24 : CertifiedModel where
  model := ⟨parent10Mul, parent10Inv, cocycle24, parent10Laws, cocycle24Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33,
      64, 64, 64, 64, 593, 593, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle25 : ℕ := 0x2ad555aa000156aaad50000000156aaad50000ab5556a8000

private theorem cocycle25Law : cocycleLaw parent10Mul cocycle25 := by
  decide +kernel

private def model25 : CertifiedModel where
  model := ⟨parent10Mul, parent10Inv, cocycle25, parent10Laws, cocycle25Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33,
      64, 64, 64, 64, 329, 329, 857, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle26 : ℕ := 0x156ab1e3366c0000d9b31e355aaab558f19b3600006cd98f1aad5

private theorem cocycle26Law : cocycleLaw parent10Mul cocycle26 := by
  decide +kernel

private def model26 : CertifiedModel where
  model := ⟨parent10Mul, parent10Inv, cocycle26, parent10Laws, cocycle26Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      64, 64, 64, 64, 329, 329, 857, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle27 : ℕ := 0x5c71b8e20002e38dc7100000002e38dc71000171c6e388000

private theorem cocycle27Law : cocycleLaw parent11Mul cocycle27 := by
  decide +kernel

private def model27 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle27, parent11Laws, cocycle27Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      17, 17, 17, 17, 33, 33, 33, 33, 33, 33, 33, 33,
      33, 33, 33, 33, 329, 329, 329, 1385] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle28 : ℕ := 0x31e363c600018f1b1e3000000018f1b1e30000c78d8f18000

private theorem cocycle28Law : cocycleLaw parent11Mul cocycle28 := by
  decide +kernel

private def model28 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle28, parent11Laws, cocycle28Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      33, 33, 33, 33, 65, 593, 593, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle29 : ℕ := 0x156adc71ed480003b525c7155aaab56e38f6a40001da92e38aad5

private theorem cocycle29Law : cocycleLaw parent11Mul cocycle29 := by
  decide +kernel

private def model29 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle29, parent11Laws, cocycle29Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32,
      33, 33, 33, 33, 65, 593, 593, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle30 : ℕ := 0x156ac747db2400036c9474755aaab563a3ed920001b64a3a3aad5

private theorem cocycle30Law : cocycleLaw parent11Mul cocycle30 := by
  decide +kernel

private def model30 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle30, parent11Laws, cocycle30Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      33, 33, 33, 33, 329, 329, 857, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle31 : ℕ := 0x23a3dc71366c0000d9b5c718e8f1d1ee389b3600006cdae38c747

private theorem cocycle31Law : cocycleLaw parent11Mul cocycle31 := by
  decide +kernel

private def model31 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle31, parent11Laws, cocycle31Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 329, 329, 857, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle32 : ℕ := 0x156adc71ed480003b525c7155aaab56e38f6a40001da92e38aad5

private theorem cocycle32Law : cocycleLaw parent12Mul cocycle32 := by
  decide +kernel

private def model32 : CertifiedModel where
  model := ⟨parent12Mul, parent12Inv, cocycle32, parent12Laws, cocycle32Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 329, 329, 857, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle33 : ℕ := 0x27f529bf960c78fe5863786a3a13fb1bc4d5363c7354e94db51d

private theorem cocycle33Law : cocycleLaw parent13Mul cocycle33 := by
  decide +kernel

private def model33 : CertifiedModel where
  model := ⟨parent13Mul, parent13Inv, cocycle33, parent13Laws, cocycle33Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 593, 593, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle34 : ℕ := 0x2ad555aa000156aaad50000000156aaad50000ab5556a8000

private theorem cocycle34Law : cocycleLaw parent11Mul cocycle34 := by
  decide +kernel

private def model34 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle34, parent11Laws, cocycle34Law⟩
  profile := ([17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 329, 329, 329, 1385] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle35 : ℕ := 0x156ab1e3366c0000d9b31e355aaab558f19b3600006cd98f1aad5

private theorem cocycle35Law : cocycleLaw parent11Mul cocycle35 := by
  decide +kernel

private def model35 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle35, parent11Laws, cocycle35Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 329, 329, 329, 1385] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle36 : ℕ := 0x0

private theorem cocycle36Law : cocycleLaw parent5Mul cocycle36 := by
  decide +kernel

private def model36 : CertifiedModel where
  model := ⟨parent5Mul, parent5Inv, cocycle36, parent5Laws, cocycle36Law⟩
  profile := ([64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 65, 65,
      65, 65, 65, 65, 592, 592, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle37 : ℕ := 0x0

private theorem cocycle37Law : cocycleLaw parent6Mul cocycle37 := by
  decide +kernel

private def model37 : CertifiedModel where
  model := ⟨parent6Mul, parent6Inv, cocycle37, parent6Laws, cocycle37Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33,
      64, 64, 65, 65, 592, 592, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle38 : ℕ := 0x3c5552fe30c6c720059bb9e25da82b488f43b3bc07feda68c6492a

private theorem cocycle38Law : cocycleLaw parent10Mul cocycle38 := by
  decide +kernel

private def model38 : CertifiedModel where
  model := ⟨parent10Mul, parent10Inv, cocycle38, parent10Laws, cocycle38Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33,
      64, 64, 64, 64, 592, 592, 593, 593] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle39 : ℕ := 0x0

private theorem cocycle39Law : cocycleLaw parent7Mul cocycle39 := by
  decide +kernel

private def model39 : CertifiedModel where
  model := ⟨parent7Mul, parent7Inv, cocycle39, parent7Laws, cocycle39Law⟩
  profile := ([17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 65, 65, 296, 296, 329, 1385] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle40 : ℕ := 0x0

private theorem cocycle40Law : cocycleLaw parent8Mul cocycle40 := by
  decide +kernel

private def model40 : CertifiedModel where
  model := ⟨parent8Mul, parent8Inv, cocycle40, parent8Laws, cocycle40Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 65, 65, 296, 296, 857, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle41 : ℕ := 0x0

private theorem cocycle41Law : cocycleLaw parent9Mul cocycle41 := by
  decide +kernel

private def model41 : CertifiedModel where
  model := ⟨parent9Mul, parent9Inv, cocycle41, parent9Laws, cocycle41Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 65, 65, 296, 296, 329, 1385] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle42 : ℕ := 0x3c19b539c6faa7201d6a11fcf6726cfd8f30ad8c07f2a292f184b6

private theorem cocycle42Law : cocycleLaw parent11Mul cocycle42 := by
  decide +kernel

private def model42 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle42, parent11Laws, cocycle42Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17,
      17, 17, 17, 17, 32, 32, 32, 32, 32, 32, 32, 32,
      33, 33, 64, 64, 296, 296, 857, 857] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle43 : ℕ := 0x3c19b0fedd7487203352cd8df6726cff6cbd6a9c07e5befcc904b6

private theorem cocycle43Law : cocycleLaw parent11Mul cocycle43 := by
  decide +kernel

private def model43 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle43, parent11Laws, cocycle43Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17,
      32, 32, 33, 33, 296, 296, 593, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle44 : ℕ := 0x3d4f18fed82e272026384d8da3d8c7ab6cbfc7cc07ef0bbcc92e63

private theorem cocycle44Law : cocycleLaw parent11Mul cocycle44 := by
  decide +kernel

private def model44 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle44, parent11Laws, cocycle44Law⟩
  profile := ([16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17,
      32, 32, 33, 33, 296, 296, 593, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle45 : ℕ := 0x0

private theorem cocycle45Law : cocycleLaw parent10Mul cocycle45 := by
  decide +kernel

private def model45 : CertifiedModel where
  model := ⟨parent10Mul, parent10Inv, cocycle45, parent10Laws, cocycle45Law⟩
  profile := ([64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
      64, 64, 64, 64, 65, 65, 65, 65, 65, 65, 65, 65,
      65, 65, 65, 65, 65, 65, 1121, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle46 : ℕ := 0x0

private theorem cocycle46Law : cocycleLaw parent11Mul cocycle46 := by
  decide +kernel

private def model46 : CertifiedModel where
  model := ⟨parent11Mul, parent11Inv, cocycle46, parent11Laws, cocycle46Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33,
      33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33,
      65, 65, 65, 65, 65, 65, 593, 1649] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle47 : ℕ := 0x0

private theorem cocycle47Law : cocycleLaw parent12Mul cocycle47 := by
  decide +kernel

private def model47 : CertifiedModel where
  model := ⟨parent12Mul, parent12Inv, cocycle47, parent12Laws, cocycle47Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      65, 65, 65, 65, 65, 65, 593, 1649] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle48 : ℕ := 0x0

private theorem cocycle48Law : cocycleLaw parent13Mul cocycle48 := by
  decide +kernel

private def model48 : CertifiedModel where
  model := ⟨parent13Mul, parent13Inv, cocycle48, parent13Laws, cocycle48Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33,
      64, 64, 64, 64, 65, 65, 1121, 1121] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle49 : ℕ := 0x27398e8f81f939cc747c0fd81fa3a3a739c0fd1d1d39c8000

private theorem cocycle49Law : cocycleLaw parent14Mul cocycle49 := by
  decide +kernel

private def model49 : CertifiedModel where
  model := ⟨parent14Mul, parent14Inv, cocycle49, parent14Laws, cocycle49Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33,
      33, 33, 33, 33, 33, 33, 857, 1385] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle50 : ℕ := 0x11f8b4cb82bfa9a8d6b7474a55b4ab7a3a1ad6d4d5057da65a3f1

private theorem cocycle50Law : cocycleLaw parent14Mul cocycle50 := by
  decide +kernel

private def model50 : CertifiedModel where
  model := ⟨parent14Mul, parent14Inv, cocycle50, parent14Laws, cocycle50Law⟩
  profile := ([32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
      32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33,
      33, 33, 33, 33, 33, 33, 857, 1385] : List ℕ)
  profile_eq := by decide +kernel

private def cocycle51 : ℕ := 0x0

private theorem cocycle51Law : cocycleLaw parent14Mul cocycle51 := by
  decide +kernel

private def model51 : CertifiedModel where
  model := ⟨parent14Mul, parent14Inv, cocycle51, parent14Laws, cocycle51Law⟩
  profile := ([65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65,
      65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65,
      65, 65, 65, 65, 65, 65, 65, 2177] : List ℕ)
  profile_eq := by decide +kernel

end

private def orderThirtyTwoModels : Fin 51 → CertifiedModel :=
  ![model1, model2, model3, model4, model5, model6, model7, model8,
    model9, model10, model11, model12, model13, model14, model15, model16,
    model17, model18, model19, model20, model21, model22, model23, model24,
    model25, model26, model27, model28, model29, model30, model31, model32,
    model33, model34, model35, model36, model37, model38, model39, model40,
    model41, model42, model43, model44, model45, model46, model47, model48,
    model49, model50, model51]

private def orderThirtyTwoGroups (i : Fin 51) : FiniteGrp.{0} :=
  @FiniteGrp.of Extension (orderThirtyTwoModels i).model.group inferInstance

private theorem orderThirtyTwoGroups_card (i : Fin 51) : Nat.card (orderThirtyTwoGroups i) = 32 := by
  change Nat.card Extension = 32
  rw [Nat.card_prod, Nat.card_fin, Nat.card_zmod]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem orderThirtyTwoProfiles_injective :
    Function.Injective (fun i => (orderThirtyTwoModels i).profile) := by
  decide +kernel

/-- There are at least 51 isomorphism classes of groups of order thirty-two. -/
theorem fifty_one_le_g_thirty_two : 51 ≤ g 32 := by
  let f (i : Fin 51) := cls (orderThirtyTwoGroups i)
  have hf : Function.Injective f := by
    intro i j h
    obtain ⟨e⟩ := (cls_eq_iff (orderThirtyTwoGroups i) (orderThirtyTwoGroups j)).mp h
    apply orderThirtyTwoProfiles_injective
    change (orderThirtyTwoModels i).profile = (orderThirtyTwoModels j).profile
    rw [← (orderThirtyTwoModels i).profile_eq, ← (orderThirtyTwoModels j).profile_eq]
    exact @groupProfile_eq_of_mulEquiv Extension Extension (orderThirtyTwoModels i).model.group
      (orderThirtyTwoModels j).model.group _ _ _ _ e
  have hsub : Set.range f ⊆ cls '' {G : FiniteGrp.{0} | Nat.card G = 32} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨orderThirtyTwoGroups i, orderThirtyTwoGroups_card i, rfl⟩
  have hcard := Set.ncard_le_ncard hsub (classes_finite 32)
  rwa [Set.ncard_range_of_injective hf, Nat.card_fin] at hcard

/-- The order-thirty-two witnesses also give the lower bound used at exponent five. -/
theorem thirty_four_le_g_thirty_two : 34 ≤ g 32 :=
  (by decide : 34 ≤ 51).trans fifty_one_le_g_thirty_two

end Erdos1160

/-- info: 'Erdos1160.fifty_one_le_g_thirty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fifty_one_le_g_thirty_two
