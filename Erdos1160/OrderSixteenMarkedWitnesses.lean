module

public import Erdos1160.OrderEightBinaryCharacters
public import Erdos1160.OrderSixteenMarkedTables
import Mathlib.Tactic.FinCases

/-!
# Marked isomorphisms for binary extensions of the order-eight groups

The table records a representative index and both directions of a permutation
for each normalized cocycle and character of the quotient.
-/

@[expose] public section

namespace Erdos1160

private def witnessTable : Fin 5 → Array (Fin 42 × ℕ × ℕ) :=
  ![
    #[
      (0, 0xfedcba9876543210, 0xfedcba9876543210),
      (1, 0xfedcba9876543210, 0xfedcba9876543210),
      (2, 0xfedcba9876543210, 0xfedcba9876543210),
      (3, 0xfedcba9876543210, 0xfedcba9876543210)],
    #[
      (4, 0xfedcba9876543210, 0xfedcba9876543210),
      (5, 0xfedcba9876543210, 0xfedcba9876543210),
      (6, 0xfedcba9876543210, 0xfedcba9876543210),
      (5, 0xbe9cfad836147250, 0xbe9cfad836147250),
      (0, 0x98fe7654dcba3210, 0xdc7654feba983210),
      (7, 0xfedcba9876543210, 0xfedcba9876543210),
      (1, 0x98fe7654dcba3210, 0xdc7654feba983210),
      (7, 0xb61c72d83e94fa50, 0x369cf258be147ad0),
      (8, 0xfedcba9876543210, 0xfedcba9876543210),
      (9, 0xfedcba9876543210, 0xfedcba9876543210),
      (10, 0xfedcba9876543210, 0xfedcba9876543210),
      (9, 0x369c72d8be14fa50, 0x369c72d8be14fa50),
      (11, 0xfedcba9876543210, 0xfedcba9876543210),
      (12, 0xfedcba9876543210, 0xfedcba9876543210),
      (13, 0xfedcba9876543210, 0xfedcba9876543210),
      (12, 0x3e1cfad8b6947250, 0xbe9c7a583614f2d0),
      (14, 0xfedcba9876543210, 0xfedcba9876543210),
      (15, 0xfedcba9876543210, 0xfedcba9876543210),
      (16, 0xfedcba9876543210, 0xfedcba9876543210),
      (15, 0x369c72d8be14fa50, 0x369c72d8be14fa50),
      (8, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (9, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (10, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (9, 0x9cbe72d81436fa50, 0x3c9ed2f8b4165a70),
      (0, 0xfedc7654ba983210, 0xfedc7654ba983210),
      (7, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (1, 0xfedc7654ba983210, 0xfedc7654ba983210),
      (7, 0x1c3e72d894b6fa50, 0x3c9e5278b416daf0),
      (17, 0xfedcba9876543210, 0xfedcba9876543210),
      (18, 0xfedcba9876543210, 0xfedcba9876543210),
      (18, 0xedcf98ba47653210, 0xcfed98ba65473210),
      (18, 0xe943d872cb61fa50, 0x3fb762ea951dc840)],
    #[
      (19, 0xfedcba9876543210, 0xfedcba9876543210),
      (20, 0xfedcba9876543210, 0xfedcba9876543210),
      (20, 0xfdecb9a875643120, 0xfdecb9a875643120),
      (20, 0xfdce9ba875461320, 0xfceda9b874652130),
      (20, 0xdfec9ba857641320, 0xedfca9b865742130),
      (20, 0xdfceb9a857463120, 0xecfdb9a864753120),
      (20, 0xdcfeba9854763210, 0xdcfeba9854763210),
      (20, 0xdcbafe9854327610, 0xbafedc9832765410),
      (21, 0xfedcba9876543210, 0xfedcba9876543210),
      (22, 0xfedcba9876543210, 0xfedcba9876543210),
      (23, 0xfedcba9876543210, 0xfedcba9876543210),
      (22, 0x745e1ab8fcd69230, 0x7c569a38f4de12b0),
      (24, 0xfedcba9876543210, 0xfedcba9876543210),
      (24, 0xfeabcd9876234510, 0xfeabcd9876234510),
      (24, 0x745e1ab8fcd69230, 0x7c569a38f4de12b0),
      (24, 0x74296db8fca1e530, 0x73a695c8fb2e1d40),
      (21, 0xefdcab9867542310, 0xefdcab9867542310),
      (22, 0xefdcab9867542310, 0xefdcab9867542310),
      (24, 0xefdcab9867542310, 0xefdcab9867542310),
      (24, 0xefabdc9867235410, 0xefbacd9867324510),
      (23, 0xefdcab9867542310, 0xefdcab9867542310),
      (22, 0x475ea1b8cfd62930, 0x6c579b28e4df13a0),
      (24, 0x475ea1b8cfd62930, 0x6c579b28e4df13a0),
      (24, 0x4729d6b8cfa15e30, 0x62b795c8ea3f1d40),
      (21, 0x43e9daf8cb615270, 0x9db76ac8153fe240),
      (22, 0xe9cbdaf861435270, 0x9fbdcae817354260),
      (24, 0x34e9adf8bc612570, 0x9da67bc8152ef340),
      (24, 0xe9cbdaf861435270, 0x9fbdcae817354260),
      (24, 0x43e9daf8cb615270, 0x9db76ac8153fe240),
      (24, 0x9ecbadf816432570, 0x9eadcbf816254370),
      (22, 0x43e9daf8cb615270, 0x9db76ac8153fe240),
      (23, 0x43e9daf8cb615270, 0x9db76ac8153fe240),
      (21, 0x4e39dfa8c6b15720, 0xaeb759c8263fd140),
      (24, 0x3e49afd8b6c12750, 0xae957bc8261df340),
      (22, 0xec9bdfa864135720, 0xafbec9d827364150),
      (24, 0xec9bdfa864135720, 0xafbec9d827364150),
      (24, 0x4e39dfa8c6b15720, 0xaeb759c8263fd140),
      (22, 0x4e39dfa8c6b15720, 0xaeb759c8263fd140),
      (24, 0x9cebafd814632750, 0xad9ecbf825164370),
      (23, 0x4e39dfa8c6b15720, 0xaeb759c8263fd140),
      (25, 0xfedcba9876543210, 0xfedcba9876543210),
      (26, 0xfedcba9876543210, 0xfedcba9876543210),
      (27, 0xfedcba9876543210, 0xfedcba9876543210),
      (26, 0x64df9ba8ec571320, 0xc7d6a9b84f5e2130),
      (27, 0x6fdc2b98e754a310, 0xe7dca3986f542b10),
      (26, 0xc6df39a84e57b120, 0xc6df39a84e57b120),
      (27, 0xc6df39a84e57b120, 0xc6df39a84e57b120),
      (28, 0xfedcba9876543210, 0xfedcba9876543210),
      (21, 0x4edf39a8c657b120, 0xced739a8465fb120),
      (24, 0x3eaf49d8b627c150, 0xce937da8461bf520),
      (24, 0xecdf9ba864571320, 0xcfdea9b847562130),
      (22, 0xecdf9ba864571320, 0xcfdea9b847562130),
      (24, 0x4edf39a8c657b120, 0xced739a8465fb120),
      (22, 0x4edf39a8c657b120, 0xced739a8465fb120),
      (23, 0x4edf39a8c657b120, 0xced739a8465fb120),
      (24, 0x9cafebd814276350, 0xcb9eadf843162570),
      (21, 0x64397da8ecb1f520, 0x37a659c8bf2ed140),
      (24, 0x63497ad8ebc1f250, 0x37956ac8bf1de240),
      (24, 0x64397da8ecb1f520, 0x37a659c8bf2ed140),
      (22, 0x64397da8ecb1f520, 0x37a659c8bf2ed140),
      (22, 0x4e9b7da8c613f520, 0x3ea7c9d8b62f4150),
      (24, 0x4e9b7da8c613f520, 0x3ea7c9d8b62f4150),
      (24, 0x49eb7ad8c163f250, 0x3d97cae8b51f4260),
      (23, 0x64397da8ecb1f520, 0x37a659c8bf2ed140),
      (21, 0xcbdae9f843526170, 0x9bdfeca813576420),
      (22, 0x61dacbf8e9524370, 0x97dbac681f5324e0),
      (24, 0x61dacbf8e9524370, 0x97dbac681f5324e0),
      (24, 0xbcade9f834256170, 0x9bcefda813467520),
      (24, 0xcbdae9f843526170, 0x9bdfeca813576420),
      (24, 0x16adcbf89e254370, 0x96cbad781e4325f0),
      (23, 0xcbdae9f843526170, 0x9bdfeca813576420),
      (22, 0xcbdae9f843526170, 0x9bdfeca813576420),
      (21, 0x67cdba98ef453210, 0x67cdba98ef453210),
      (22, 0x67cdba98ef453210, 0x67cdba98ef453210),
      (24, 0x67bacd98ef324510, 0x67abdc98ef235410),
      (24, 0x67cdba98ef453210, 0x67cdba98ef453210),
      (22, 0x476d1ab8cfe59230, 0x65c79a38ed4f12b0),
      (23, 0x67cdba98ef453210, 0x67cdba98ef453210),
      (24, 0x476d1ab8cfe59230, 0x65c79a38ed4f12b0),
      (24, 0x471a6db8cf92e530, 0x63a79c58eb2f14d0),
      (21, 0x76cdab98fe452310, 0x76cdab98fe452310),
      (22, 0x76cdab98fe452310, 0x76cdab98fe452310),
      (22, 0x746da1b8fce52930, 0x75c69b28fd4e13a0),
      (23, 0x76cdab98fe452310, 0x76cdab98fe452310),
      (24, 0x76badc98fe325410, 0x76badc98fe325410),
      (24, 0x76cdab98fe452310, 0x76cdab98fe452310),
      (24, 0x746da1b8fce52930, 0x75c69b28fd4e13a0),
      (24, 0x741ad6b8fc925e30, 0x72b69c58fa3e14d0),
      (4, 0xc8fb7362ead95140, 0xd75fc64eb931a820),
      (6, 0xc8fb7362ead95140, 0xd75fc64eb931a820),
      (5, 0x8cfb3762aed91540, 0xd65ec74fa921b830),
      (5, 0x8cbf7362ae9d5140, 0xc64ed75fb931a820),
      (5, 0xc8fb7362ead95140, 0xd75fc64eb931a820),
      (5, 0xc8bf3762ea9d1540, 0xc74fd65ea921b830),
      (5, 0xc4f7b3a2e6d59180, 0xd75fb931c64ea820),
      (5, 0xc4b3f7a2e691d580, 0xb73fd951a62ec840),
      (25, 0x76badc98fe325410, 0x76badc98fe325410),
      (26, 0x76badc98fe325410, 0x76badc98fe325410),
      (26, 0xec9bdfa864135720, 0xafbec9d827364150),
      (27, 0x76badc98fe325410, 0x76badc98fe325410),
      (27, 0xe72bdc986fa35410, 0x6fbac598e7324d10),
      (26, 0x4e39dfa8c6b15720, 0xaeb759c8263fd140),
      (28, 0x76badc98fe325410, 0x76badc98fe325410),
      (27, 0x4e39dfa8c6b15720, 0xaeb759c8263fd140),
      (25, 0xe74dba986fc53210, 0x6fc5ba98e74d3210),
      (26, 0xe74dba986fc53210, 0x6fc5ba98e74d3210),
      (26, 0x647d39a8ecf5b120, 0x57c639a8df4eb120),
      (27, 0xfe4d2b9876c5a310, 0xfec5a398764d2b10),
      (26, 0x4e7d9ba8c6f51320, 0x5ec7a9b8d64f2130),
      (27, 0xe74dba986fc53210, 0x6fc5ba98e74d3210),
      (27, 0x647d39a8ecf5b120, 0x57c639a8df4eb120),
      (28, 0xe74dba986fc53210, 0x6fc5ba98e74d3210),
      (21, 0xec7d39a864f5b120, 0x5fce39a8d746b120),
      (24, 0xeb7a49d863f2c150, 0x5f93eca8d71b6420),
      (22, 0xec7d39a864f5b120, 0x5fce39a8d746b120),
      (24, 0xec7d39a864f5b120, 0x5fce39a8d746b120),
      (22, 0xc67d9ba84ef51320, 0x56cfa9b8de472130),
      (24, 0xc67d9ba84ef51320, 0x56cfa9b8de472130),
      (23, 0xec7d39a864f5b120, 0x5fce39a8d746b120),
      (24, 0xc17aebd849f26350, 0x5b9fac68d31724e0),
      (25, 0xe7ba4d986f32c510, 0x6fa3dc98e72b5410),
      (26, 0xe7ba4d986f32c510, 0x6fa3dc98e72b5410),
      (27, 0xfe2b4d9876a3c510, 0xfea3c598762b4d10),
      (26, 0x64397da8ecb1f520, 0x37a659c8bf2ed140),
      (26, 0x4e9b7da8c613f520, 0x3ea7c9d8b62f4150),
      (27, 0xe7ba4d986f32c510, 0x6fa3dc98e72b5410),
      (28, 0xe7ba4d986f32c510, 0x6fa3dc98e72b5410),
      (27, 0x64397da8ecb1f520, 0x37a659c8bf2ed140),
      (25, 0x425b79e8cad3f160, 0x3957c6a8b1df4e20),
      (26, 0x795bcae8f1d34260, 0x795bcae8f1d34260),
      (27, 0xf3d96ac87b51e240, 0xf3d96ac87b51e240),
      (26, 0xf3d96ac87b51e240, 0xf3d96ac87b51e240),
      (27, 0x425b79e8cad3f160, 0x3957c6a8b1df4e20),
      (28, 0x425b79e8cad3f160, 0x3957c6a8b1df4e20),
      (27, 0xcbdae9f843526170, 0x9bdfeca813576420),
      (26, 0x425b79e8cad3f160, 0x3957c6a8b1df4e20),
      (21, 0xcdbaef9845326710, 0xabefdc9823675410),
      (24, 0x6d1acfb8e5924730, 0xa7eb9c582f6314d0),
      (22, 0x6d1acfb8e5924730, 0xa7eb9c582f6314d0),
      (24, 0xbacdef9832456710, 0xabcdfe9823457610),
      (24, 0xcdbaef9845326710, 0xabefdc9823675410),
      (23, 0xcdbaef9845326710, 0xabefdc9823675410),
      (24, 0x1a6dcfb892e54730, 0xa5cb9e782d4316f0),
      (22, 0xcdbaef9845326710, 0xabefdc9823675410),
      (25, 0x7b6ad9c8f3e25140, 0x75b9eca8fd316420),
      (26, 0xe9cbdaf861435270, 0x9fbdcae817354260),
      (26, 0x7b6ad9c8f3e25140, 0x75b9eca8fd316420),
      (27, 0x7b6ad9c8f3e25140, 0x75b9eca8fd316420),
      (27, 0xe27bd9c86af35140, 0x5fb9c6a8d7314e20),
      (28, 0x7b6ad9c8f3e25140, 0x75b9eca8fd316420),
      (26, 0x43e9daf8cb615270, 0x9db76ac8153fe240),
      (27, 0x43e9daf8cb615270, 0x9db76ac8153fe240),
      (25, 0x423d97e8cab51f60, 0x29c756b8a14fde30),
      (26, 0x793dace8f1b52460, 0x79ca5be8f142d360),
      (26, 0x7b9da6c8f3152e40, 0x72c9ebd8fa416350),
      (27, 0x7b9da6c8f3152e40, 0x72c9ebd8fa416350),
      (28, 0x423d97e8cab51f60, 0x29c756b8a14fde30),
      (27, 0x423d97e8cab51f60, 0x29c756b8a14fde30),
      (27, 0x43ad9ef8cb251670, 0x9ac76db8124fe530),
      (26, 0x423d97e8cab51f60, 0x29c756b8a14fde30),
      (29, 0xfedcba9876543210, 0xfedcba9876543210),
      (30, 0xfedcba9876543210, 0xfedcba9876543210),
      (30, 0x7dec39a8f564b120, 0x7dec39a8f564b120),
      (30, 0xf54e9ba87dc61320, 0xfc65a9b874ed2130),
      (31, 0xfedcba9876543210, 0xfedcba9876543210),
      (31, 0xfe4d2b9876c5a310, 0xfec5a398764d2b10),
      (31, 0x74eda9b8fc652130, 0x7dc69ba8f54e1320),
      (31, 0xfca9edb874216530, 0xfbae9dc873261540),
      (4, 0xcf8b7632eda95410, 0xe76fc54dba329810),
      (5, 0x8fcb3672ade91450, 0xe56dc74f9a12b830),
      (6, 0xcf8b7632eda95410, 0xe76fc54dba329810),
      (5, 0x8bcf7632a9ed5410, 0xc54de76fba329810),
      (5, 0xcf8b7632eda95410, 0xe76fc54dba329810),
      (5, 0xcf47ba32ed659810, 0xe76fba32c54d9810),
      (5, 0xcb8f3672e9ad1450, 0xc74fe56d9a12b830),
      (5, 0xcb43fa72e961d850, 0xb73fea62951dc840),
      (25, 0xeb7a49d863f2c150, 0x5f93eca8d71b6420),
      (27, 0xf2eb49d87a63c150, 0xfd93c6a8751b4e20),
      (26, 0xeb7a49d863f2c150, 0x5f93eca8d71b6420),
      (26, 0x63497ad8ebc1f250, 0x37956ac8bf1de240),
      (26, 0x49eb7ad8c163f250, 0x3d97cae8b51f4260),
      (28, 0xeb7a49d863f2c150, 0x5f93eca8d71b6420),
      (27, 0xeb7a49d863f2c150, 0x5f93eca8d71b6420),
      (27, 0x63497ad8ebc1f250, 0x37956ac8bf1de240),
      (25, 0xc52bfe984da37610, 0xba6fc59832e74d10),
      (27, 0x7d39eca8f5b16420, 0x7bea59c8f362d140),
      (26, 0xf59b4ea87d13c620, 0xfa63c9d872eb4150),
      (26, 0x7d39eca8f5b16420, 0x7bea59c8f362d140),
      (27, 0xc52bfe984da37610, 0xba6fc59832e74d10),
      (27, 0x4dba6f98c532e710, 0xa3e7dc982b6f5410),
      (28, 0xc52bfe984da37610, 0xba6fc59832e74d10),
      (26, 0xc52bfe984da37610, 0xba6fc59832e74d10),
      (21, 0xcdefba9845673210, 0xcdefba9845673210),
      (24, 0x6dcf1ab8e5479230, 0xc7ed9a384f6512b0),
      (24, 0xbaefcd9832674510, 0xcdabfe9845237610),
      (22, 0x6dcf1ab8e5479230, 0xc7ed9a384f6512b0),
      (24, 0xcdefba9845673210, 0xcdefba9845673210),
      (23, 0xcdefba9845673210, 0xcdefba9845673210),
      (22, 0xcdefba9845673210, 0xcdefba9845673210),
      (24, 0x1acf6db89247e530, 0xc3ad9e784b2516f0),
      (21, 0xcdabfe9845237610, 0xbaefcd9832674510),
      (24, 0x6da1fcb8e5297430, 0xb7ea9d483f6215c0),
      (24, 0xbadcfe9832547610, 0xbadcfe9832547610),
      (22, 0x6da1fcb8e5297430, 0xb7ea9d483f6215c0),
      (23, 0xcdabfe9845237610, 0xbaefcd9832674510),
      (24, 0xcdabfe9845237610, 0xbaefcd9832674510),
      (24, 0x1ad6fcb8925e7430, 0xb4da9e783c5216f0),
      (22, 0xcdabfe9845237610, 0xbaefcd9832674510),
      (25, 0xf32e9dc87ba61540, 0xfca965b87421ed30),
      (26, 0x79ac3de8f124b560, 0x79ac3de8f124b560),
      (27, 0xf32e9dc87ba61540, 0xfca965b87421ed30),
      (26, 0xf32e9dc87ba61540, 0xfca965b87421ed30),
      (28, 0xf32e9dc87ba61540, 0xfca965b87421ed30),
      (27, 0x6a3f9dc8e2b71540, 0xc7a95eb84f21d630),
      (26, 0xca1f3de84297b560, 0xc9af3e584127b6d0),
      (27, 0xe9bcadf861342570, 0x9facdbe817245360),
      (21, 0x45feab98cd762310, 0xdc67ab9854ef2310),
      (24, 0xe5fca1b86d742930, 0xdf6c9b2857e413a0),
      (22, 0xe5fca1b86d742930, 0xdf6c9b2857e413a0),
      (24, 0x32fedc98ba765410, 0xdcba76985432fe10),
      (23, 0x45feab98cd762310, 0xdc67ab9854ef2310),
      (24, 0x45feab98cd762310, 0xdc67ab9854ef2310),
      (22, 0x45feab98cd762310, 0xdc67ab9854ef2310),
      (24, 0x92fcd6b81a745e30, 0xd2bc96f85a341e70),
      (25, 0x4d6fba98c5e73210, 0xc5e7ba984d6f3210),
      (27, 0x7dec39a8f564b120, 0x7dec39a8f564b120),
      (26, 0x7dec39a8f564b120, 0x7dec39a8f564b120),
      (26, 0xf54e9ba87dc61320, 0xfc65a9b874ed2130),
      (27, 0xc5fe2b984d76a310, 0xdc6fa39854e72b10),
      (27, 0x4d6fba98c5e73210, 0xc5e7ba984d6f3210),
      (26, 0x4d6fba98c5e73210, 0xc5e7ba984d6f3210),
      (28, 0x4d6fba98c5e73210, 0xc5e7ba984d6f3210),
      (25, 0xf23e9cd87ab61450, 0xfc9a56b87412de30),
      (27, 0xf23e9cd87ab61450, 0xfc9a56b87412de30),
      (26, 0x7a9c3ed8f214b650, 0x7a9c3ed8f214b650),
      (26, 0xf23e9cd87ab61450, 0xfc9a56b87412de30),
      (28, 0xf23e9cd87ab61450, 0xfc9a56b87412de30),
      (26, 0xc1af3ed84927b650, 0xca9f3d684217b5e0),
      (27, 0x63af9cd8eb271450, 0xc79a6db84f12e530),
      (27, 0xeb9cafd863142750, 0xaf9cebd827146350),
      (4, 0xcfba4732ed986510, 0xe76fdc54a32b9810),
      (5, 0x8fbe4372ad9c6150, 0xec64d75f931ba820),
      (5, 0x8bfe4732a9dc6510, 0xdc54e76fa32b9810),
      (6, 0xcfba4732ed986510, 0xe76fdc54a32b9810),
      (5, 0xcf768b32ed54a910, 0xe76fa32bdc549810),
      (5, 0xcfba4732ed986510, 0xe76fdc54a32b9810),
      (5, 0xcbfa4372e9d86150, 0xd75fec64931ba820),
      (5, 0xcb368f72e914ad50, 0xa72fe36b9c14d850),
      (21, 0x7dec39a8f564b120, 0x7dec39a8f564b120),
      (23, 0x7dec39a8f564b120, 0x7dec39a8f564b120),
      (22, 0x7dec39a8f564b120, 0x7dec39a8f564b120),
      (22, 0xf54e9ba87dc61320, 0xfc65a9b874ed2130),
      (24, 0x7dec39a8f564b120, 0x7dec39a8f564b120),
      (24, 0xf54e9ba87dc61320, 0xfc65a9b874ed2130),
      (24, 0x7aeb49d8f263c150, 0x7d93cea8f51b4620),
      (24, 0xf249ebd87ac16350, 0xfb95a6c8731d2e40),
      (25, 0xdcbafe9854327610, 0xbafedc9832765410),
      (27, 0x579beca8df136420, 0x6b7ac9d8e3f24150),
      (27, 0xdc2b6f9854a3e710, 0xa3fec5982b764d10),
      (27, 0xdcbafe9854327610, 0xbafedc9832765410),
      (26, 0x579beca8df136420, 0x6b7ac9d8e3f24150),
      (26, 0x57394ea8dfb1c620, 0x6a7359c8e2fbd140),
      (28, 0xdcbafe9854327610, 0xbafedc9832765410),
      (26, 0xdcbafe9854327610, 0xbafedc9832765410),
      (4, 0xdc8b4732fea96510, 0x76fec54da32b9810),
      (5, 0xd8cb4372fae96150, 0x75fdc64e931ba820),
      (5, 0xdc8b4732fea96510, 0x76fec54da32b9810),
      (5, 0xdc478b32fe65a910, 0x76fea32bc54d9810),
      (6, 0xdc8b4732fea96510, 0x76fec54da32b9810),
      (5, 0x98cf4732baed6510, 0xc54d76fea32b9810),
      (5, 0x9c8f4372bead6150, 0xc64e75fd931ba820),
      (5, 0x9c438f72be61ad50, 0xa62e73fb951dc840),
      (25, 0xb67a9cd83ef21450, 0x569afcb8de127430),
      (27, 0x27eb9cd8af631450, 0x6d9ac7b8e5124f30),
      (26, 0x9c7a3ed814f2b650, 0x5a9e3cf8d216b470),
      (28, 0xb67a9cd83ef21450, 0x569afcb8de127430),
      (26, 0xb67a9cd83ef21450, 0x569afcb8de127430),
      (26, 0x27493ed8afc1b650, 0x6a9537c8e21dbf40),
      (27, 0xb67a9cd83ef21450, 0x569afcb8de127430),
      (27, 0x3e49afd8b6c12750, 0xae957bc8261df340),
      (29, 0xe74dba986fc53210, 0x6fc5ba98e74d3210),
      (30, 0xe74dba986fc53210, 0x6fc5ba98e74d3210),
      (31, 0x6fdc2b98e754a310, 0xe7dca3986f542b10),
      (31, 0xe74dba986fc53210, 0x6fc5ba98e74d3210),
      (30, 0xdfec9ba857641320, 0xedfca9b865742130),
      (30, 0xdf4e39a857c6b120, 0xecf539a8647db120),
      (31, 0x4f5ea9b8c7d62130, 0xec579ba864df1320),
      (31, 0xc71aedb84f926530, 0x6baf9c58e32714d0),
      (25, 0x245b97e8acd31f60, 0x2956c7b8a1de4f30),
      (26, 0x975bace81fd32460, 0x695acbf8e1d24370),
      (27, 0x245b97e8acd31f60, 0x2956c7b8a1de4f30),
      (28, 0x245b97e8acd31f60, 0x2956c7b8a1de4f30),
      (27, 0x3fd9a6c8b7512e40, 0xe2d97bc86a51f340),
      (26, 0x3fd9a6c8b7512e40, 0xe2d97bc86a51f340),
      (27, 0xbcda9ef834521670, 0x9adefcb812567430),
      (26, 0x245b97e8acd31f60, 0x2956c7b8a1de4f30),
      (25, 0xb76a9dc83fe21540, 0x65a9fcb8ed217430),
      (26, 0x97ca3de81f42b560, 0x69ad3cf8e125b470),
      (27, 0x2e7b9dc8a6f31540, 0x5ea9c7b8d6214f30),
      (28, 0xb76a9dc83fe21540, 0x65a9fcb8ed217430),
      (26, 0xb76a9dc83fe21540, 0x65a9fcb8ed217430),
      (27, 0xb76a9dc83fe21540, 0x65a9fcb8ed217430),
      (26, 0x24793de8acf1b560, 0x59a637c8d12ebf40),
      (27, 0x34e9adf8bc612570, 0x9da67bc8152ef340),
      (21, 0xdcbafe9854327610, 0xbafedc9832765410),
      (24, 0xd61afcb85e927430, 0xb6fa9c583e7214d0),
      (24, 0xdcbafe9854327610, 0xbafedc9832765410),
      (23, 0xdcbafe9854327610, 0xbafedc9832765410),
      (22, 0xd61afcb85e927430, 0xb6fa9c583e7214d0),
      (24, 0xabcdfe9823457610, 0xbacdef9832456710),
      (24, 0xa16dfcb829e57430, 0xb5ca9f683d4217e0),
      (22, 0xdcbafe9854327610, 0xbafedc9832765410),
      (25, 0x243d79e8acb5f160, 0x39c657a8b14edf20),
      (26, 0x973dcae81fb54260, 0x69cb5af8e143d270),
      (28, 0x243d79e8acb5f160, 0x39c657a8b14edf20),
      (27, 0x243d79e8acb5f160, 0x39c657a8b14edf20),
      (26, 0xb79d6ac83f15e240, 0x63c9fad8eb417250),
      (27, 0xb79d6ac83f15e240, 0x63c9fad8eb417250),
      (27, 0x34ade9f8bc256170, 0x9bc67da8134ef520),
      (26, 0x243d79e8acb5f160, 0x39c657a8b14edf20),
      (21, 0xdf4e39a857c6b120, 0xecf539a8647db120),
      (23, 0xdf4e39a857c6b120, 0xecf539a8647db120),
      (24, 0xdfec9ba857641320, 0xedfca9b865742130),
      (24, 0xdf4e39a857c6b120, 0xecf539a8647db120),
      (22, 0xdfec9ba857641320, 0xedfca9b865742130),
      (22, 0xdf4e39a857c6b120, 0xecf539a8647db120),
      (24, 0xaf3e49d827b6c150, 0xec935fa8641bd720),
      (24, 0xaf9cebd827146350, 0xeb9cafd863142750),
      (25, 0xaf3e49d827b6c150, 0xec935fa8641bd720),
      (27, 0xaf3e49d827b6c150, 0xec935fa8641bd720),
      (28, 0xaf3e49d827b6c150, 0xec935fa8641bd720),
      (26, 0x143e7ad89cb6f250, 0x3c965a78b41ed2f0),
      (26, 0x3e9c7ad8b614f250, 0x3e9c7ad8b614f250),
      (26, 0xaf3e49d827b6c150, 0xec935fa8641bd720),
      (27, 0xb6af49d83e27c150, 0xc693fda84e1b7520),
      (27, 0x3e9c7ad8b614f250, 0x3e9c7ad8b614f250),
      (4, 0xfeba7632dc985410, 0xfe76dc54ba329810),
      (5, 0xfabe3672d89c1450, 0xfc74de569a12b830),
      (5, 0xfe76ba32dc549810, 0xfe76ba32dc549810),
      (5, 0xfeba7632dc985410, 0xfe76dc54ba329810),
      (5, 0xbafe763298dc5410, 0xdc54fe76ba329810),
      (6, 0xfeba7632dc985410, 0xfe76dc54ba329810),
      (5, 0xbefa36729cd81450, 0xde56fc749a12b830),
      (5, 0xbe36fa729c14d850, 0xbe36fa729c14d850),
      (25, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (27, 0xdf4e39a857c6b120, 0xecf539a8647db120),
      (27, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (27, 0x546f2b98dce7a310, 0xc576a3984dfe2b10),
      (26, 0xdfec9ba857641320, 0xedfca9b865742130),
      (26, 0xdf4e39a857c6b120, 0xecf539a8647db120),
      (26, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (28, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (21, 0xdcefab9854672310, 0xcdfeab9845762310),
      (24, 0xd6cfa1b85e472930, 0xc6fd9b284e7513a0),
      (24, 0xdcefab9854672310, 0xcdfeab9845762310),
      (23, 0xdcefab9854672310, 0xcdfeab9845762310),
      (24, 0xabefdc9823675410, 0xcdbaef9845326710),
      (22, 0xd6cfa1b85e472930, 0xc6fd9b284e7513a0),
      (22, 0xdcefab9854672310, 0xcdfeab9845762310),
      (24, 0xa1cfd6b829475e30, 0xc2bd9f684a3517e0),
      (25, 0x3f2ed9c8b7a65140, 0xecb975a86431fd20),
      (26, 0x9ebcdaf816345270, 0x9ebcdaf816345270),
      (28, 0x3f2ed9c8b7a65140, 0xecb975a86431fd20),
      (27, 0xa63fd9c82eb75140, 0xc6b95fa84e31d720),
      (27, 0x3f2ed9c8b7a65140, 0xecb975a86431fd20),
      (26, 0x3f2ed9c8b7a65140, 0xecb975a86431fd20),
      (26, 0x349edaf8bc165270, 0x9cb67ad8143ef250),
      (27, 0x9ebcdaf816345270, 0x9ebcdaf816345270),
      (21, 0xdcabef9854236710, 0xabfecd9823764510),
      (24, 0xd6a1cfb85e294730, 0xa6fb9d482e7315c0),
      (23, 0xdcabef9854236710, 0xabfecd9823764510),
      (24, 0xdcabef9854236710, 0xabfecd9823764510),
      (24, 0xabdcef9823546710, 0xabdcef9823546710),
      (22, 0xd6a1cfb85e294730, 0xa6fb9d482e7315c0),
      (24, 0xa1d6cfb8295e4730, 0xa4db9f682c5317e0),
      (22, 0xdcabef9854236710, 0xabfecd9823764510),
      (21, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (24, 0x5efc1ab8d6749230, 0xde7c9a3856f412b0),
      (23, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (24, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (22, 0x5efc1ab8d6749230, 0xde7c9a3856f412b0),
      (24, 0x23fecd98ab764510, 0xdcab67985423ef10),
      (22, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (24, 0x29fc6db8a174e530, 0xd3ac97e85b241f60),
      (25, 0xa3fe4d982b76c510, 0xdca36f98542be710),
      (28, 0xa3fe4d982b76c510, 0xdca36f98542be710),
      (27, 0xa3fe4d982b76c510, 0xdca36f98542be710),
      (26, 0x134e7da89bc6f520, 0x3ca56978b42de1f0),
      (26, 0x39ec7da8b164f520, 0x3dac79e8b524f160),
      (27, 0xba6f4d9832e7c510, 0xc5a3fe984d2b7610),
      (26, 0xa3fe4d982b76c510, 0xdca36f98542be710),
      (27, 0x39ec7da8b164f520, 0x3dac79e8b524f160),
      (25, 0xbadcfe9832547610, 0xbadcfe9832547610),
      (28, 0xbadcfe9832547610, 0xbadcfe9832547610),
      (27, 0x2bdc6f98a354e710, 0xa3dce7982b546f10),
      (26, 0x13dfeca89b576420, 0xcbda69784352e1f0),
      (27, 0xbadcfe9832547610, 0xbadcfe9832547610),
      (26, 0xb1df4ea83957c620, 0xcad3f968425b71e0),
      (27, 0x13dfeca89b576420, 0xcbda69784352e1f0),
      (26, 0xbadcfe9832547610, 0xbadcfe9832547610),
      (29, 0x4d6fba98c5e73210, 0xc5e7ba984d6f3210),
      (31, 0xd64fa9b85ec72130, 0xc6f59ba84e7d1320),
      (31, 0x546f2b98dce7a310, 0xc576a3984dfe2b10),
      (30, 0x64df9ba8ec571320, 0xc7d6a9b84f5e2130),
      (31, 0x4d6fba98c5e73210, 0xc5e7ba984d6f3210),
      (30, 0xc6df39a84e57b120, 0xc6df39a84e57b120),
      (30, 0x4d6fba98c5e73210, 0xc5e7ba984d6f3210),
      (31, 0x1a4fedb892c76530, 0xcba59e78432d16f0),
      (25, 0x32fedc98ba765410, 0xdcba76985432fe10),
      (28, 0x32fedc98ba765410, 0xdcba76985432fe10),
      (26, 0x9becdfa813645720, 0xadbce9f825346170),
      (27, 0xa36fdc982be75410, 0xc5ba6f984d32e710),
      (27, 0x32fedc98ba765410, 0xdcba76985432fe10),
      (26, 0x394edfa8b1c65720, 0xacb579e8243df160),
      (26, 0x32fedc98ba765410, 0xdcba76985432fe10),
      (27, 0x9becdfa813645720, 0xadbce9f825346170),
      (4, 0xfbea7362d9c85140, 0xfd75ec64b931a820),
      (5, 0xf7e6b3a2d5c49180, 0xfd75b931ec64a820),
      (5, 0xfbae3762d98c1540, 0xfc74ed65a921b830),
      (5, 0xfbea7362d9c85140, 0xfd75ec64b931a820),
      (5, 0xbfae73629d8c5140, 0xec64fd75b931a820),
      (5, 0xbfea37629dc81540, 0xed65fc74a921b830),
      (6, 0xfbea7362d9c85140, 0xfd75ec64b931a820),
      (5, 0xb3e6f7a291c4d580, 0xbd35f971ac24e860),
      (25, 0xd3ac97e85b241f60, 0x29fc6db8a174e530),
      (27, 0xdabc9ef852341670, 0x9afcdeb812745630),
      (27, 0xd3ac97e85b241f60, 0x29fc6db8a174e530),
      (27, 0xd93fa6c851b72e40, 0xc2f95be84a71d360),
      (28, 0xd3ac97e85b241f60, 0x29fc6db8a174e530),
      (26, 0xd93fa6c851b72e40, 0xc2f95be84a71d360),
      (26, 0xd31face85b972460, 0xc9fa6b584172e3d0),
      (26, 0xd3ac97e85b241f60, 0x29fc6db8a174e530),
      (25, 0x3dac79e8b524f160, 0x39ec7da8b164f520),
      (27, 0xadbce9f825346170, 0x9becdfa813645720),
      (28, 0x3dac79e8b524f160, 0x39ec7da8b164f520),
      (26, 0x9d3f6ac815b7e240, 0xc3e95af84b61d270),
      (27, 0x3dac79e8b524f160, 0x39ec7da8b164f520),
      (27, 0x9d3f6ac815b7e240, 0xc3e95af84b61d270),
      (26, 0x3d1fcae8b5974260, 0xc9eb7a584163f2d0),
      (26, 0x3dac79e8b524f160, 0x39ec7da8b164f520),
      (21, 0xdacbe9f852436170, 0x9bfdcea813754620),
      (23, 0xdacbe9f852436170, 0x9bfdcea813754620),
      (24, 0xda61cbf852e94370, 0x95fbae481d7326c0),
      (24, 0xdacbe9f852436170, 0x9bfdcea813754620),
      (24, 0xadbce9f825346170, 0x9becdfa813645720),
      (24, 0xad16cbf8259e4370, 0x94ebaf581c6327d0),
      (22, 0xda61cbf852e94370, 0x95fbae481d7326c0),
      (22, 0xdacbe9f852436170, 0x9bfdcea813754620),
      (29, 0xdcbafe9854327610, 0xbafedc9832765410),
      (31, 0x65a9fcb8ed217430, 0xb76a9dc83fe21540),
      (31, 0xdcbafe9854327610, 0xbafedc9832765410),
      (30, 0xec397da864b1f520, 0x3fae59c8b726d140),
      (30, 0xc69b7da84e13f520, 0x36afc9d8be274150),
      (31, 0x4d2bfe98c5a37610, 0xbae7c598326f4d10),
      (31, 0xa9edfcb821657430, 0xbdca9fe835421760),
      (30, 0xdcbafe9854327610, 0xbafedc9832765410),
      (25, 0xa34dfe982bc57610, 0xbac56f98324de710),
      (28, 0xa34dfe982bc57610, 0xbac56f98324de710),
      (26, 0x137d4ea89bf5c620, 0x5ac36978d24be1f0),
      (27, 0xa34dfe982bc57610, 0xbac56f98324de710),
      (26, 0x397deca8b1f56420, 0x5bca79e8d342f160),
      (27, 0xba4d6f9832c5e710, 0xa3c5fe982b4d7610),
      (27, 0x397deca8b1f56420, 0x5bca79e8d342f160),
      (26, 0xa34dfe982bc57610, 0xbac56f98324de710),
      (29, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (31, 0xedfca9b865742130, 0xdfec9ba857641320),
      (30, 0x647d39a8ecf5b120, 0x57c639a8df4eb120),
      (31, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (30, 0x4e7d9ba8c6f51320, 0x5ec7a9b8d64f2130),
      (31, 0xc5fe2b984d76a310, 0xdc6fa39854e72b10),
      (30, 0x54feba98dc763210, 0xdc76ba9854fe3210),
      (31, 0x21fcedb8a9746530, 0xdbac976853241fe0),
      (29, 0x4dba6f98c532e710, 0xa3e7dc982b6f5410),
      (31, 0xd6a94fb85e21c730, 0xa6f39dc82e7b1540),
      (30, 0x649bdfa8ec135720, 0xa7b6c9d82f3e4150),
      (31, 0x542b6f98dca3e710, 0xa376c5982bfe4d10),
      (31, 0x4dba6f98c532e710, 0xa3e7dc982b6f5410),
      (30, 0xc639dfa84eb15720, 0xa6bf59c82e37d140),
      (31, 0x1aed4fb89265c730, 0xadc39e78254b16f0),
      (30, 0x4dba6f98c532e710, 0xa3e7dc982b6f5410),
      (29, 0x4bda69f8c352e170, 0x93d7eca81b5f6420),
      (30, 0x694bdaf8e1c35270, 0x97b5cae81f3d4260),
      (31, 0xda694bf852e1c370, 0x95f3aec81d7b2640),
      (31, 0x524b69f8dac3e170, 0x9375c6a81bfd4e20),
      (31, 0x4bda69f8c352e170, 0x93d7eca81b5f6420),
      (31, 0x1ead4bf89625c370, 0x9ec3ad78164b25f0),
      (30, 0xc369daf84be15270, 0x95bf6ac81d37e240),
      (30, 0x4bda69f8c352e170, 0x93d7eca81b5f6420),
      (25, 0xb5ca97e83d421f60, 0x296dfcb8a1e57430),
      (27, 0x25cb9ef8ad431670, 0x9a6dc7b812e54f30),
      (26, 0x9d7ba6c815f32e40, 0x52e9cbf8da614370),
      (28, 0xb5ca97e83d421f60, 0x296dfcb8a1e57430),
      (27, 0x9d7ba6c815f32e40, 0x52e9cbf8da614370),
      (27, 0xb5ca97e83d421f60, 0x296dfcb8a1e57430),
      (26, 0x3d79ace8b5f12460, 0x59ea7bc8d162f340),
      (26, 0xb5ca97e83d421f60, 0x296dfcb8a1e57430),
      (25, 0x5bca79e8d342f160, 0x397deca8b1f56420),
      (27, 0x52cbe9f8da436170, 0x9b7dc6a813f54e20),
      (27, 0xd97b6ac851f3e240, 0x53f9cae8db714260),
      (27, 0x5bca79e8d342f160, 0x397deca8b1f56420),
      (26, 0xd97b6ac851f3e240, 0x53f9cae8db714260),
      (28, 0x5bca79e8d342f160, 0x397deca8b1f56420),
      (26, 0xd379cae85bf14260, 0x59fb6ac8d173e240),
      (26, 0x5bca79e8d342f160, 0x397deca8b1f56420),
      (4, 0xfb73ea62d951c840, 0xfb73ea62d951c840),
      (5, 0xf7b3e6a2d591c480, 0xfb73d951ea62c840),
      (5, 0xfb73ea62d951c840, 0xfb73ea62d951c840),
      (5, 0xfb37ae62d9158c40, 0xfa72eb63c941d850),
      (5, 0xbf73ae629d518c40, 0xea62fb73d951c840),
      (5, 0xbf37ea629d15c840, 0xeb63fa72c941d850),
      (5, 0xb3f7e6a291d5c480, 0xdb53f971ca42e860),
      (6, 0xfb73ea62d951c840, 0xfb73ea62d951c840)],
    #[
      (21, 0xce46df57b931a820, 0xaebf73628c9d5140),
      (22, 0x6ce4df571b93a820, 0xadbe63528f9c4170),
      (22, 0xce46df57b931a820, 0xaebf73628c9d5140),
      (23, 0xce46df57b931a820, 0xaebf73628c9d5140),
      (32, 0xfedcba9876543210, 0xfedcba9876543210),
      (33, 0xfedcba9876543210, 0xfedcba9876543210),
      (34, 0xfedcba9876543210, 0xfedcba9876543210),
      (35, 0xfedcba9876543210, 0xfedcba9876543210),
      (36, 0xfedcba9876543210, 0xfedcba9876543210),
      (37, 0xfedcba9876543210, 0xfedcba9876543210),
      (37, 0xcf6dba9847e53210, 0xe5cfba986d473210),
      (38, 0xfedcba9876543210, 0xfedcba9876543210),
      (14, 0xcd4f98ba67e53210, 0xc5ef98ba674d3210),
      (16, 0xcd4f98ba67e53210, 0xc5ef98ba674d3210),
      (15, 0xcd4f98ba67e53210, 0xc5ef98ba674d3210),
      (15, 0xc943d872eb61fa50, 0x37bf62ea951dc840),
      (14, 0xfc7e98ba56d43210, 0xfc5e98bad6743210),
      (15, 0xfc7e98ba56d43210, 0xfc5e98bad6743210),
      (16, 0xfc7e98ba56d43210, 0xfc5e98bad6743210),
      (15, 0x3cb6d8721e94fa50, 0x36bed25a9c14f870),
      (39, 0xfedcba9876543210, 0xfedcba9876543210),
      (40, 0xfedcba9876543210, 0xfedcba9876543210),
      (40, 0xcf6dba9847e53210, 0xe5cfba986d473210),
      (41, 0xfedcba9876543210, 0xfedcba9876543210),
      (32, 0x476dba98cfe53210, 0x65c7ba98ed4f3210),
      (34, 0x476dba98cfe53210, 0x65c7ba98ed4f3210),
      (33, 0x476dba98cfe53210, 0x65c7ba98ed4f3210),
      (35, 0x476dba98cfe53210, 0x65c7ba98ed4f3210),
      (11, 0xfb73ea62d951c840, 0xfb73ea62d951c840),
      (12, 0xfb73ea62d951c840, 0xfb73ea62d951c840),
      (12, 0x3fb7ea621d95c840, 0xeb63da52c941f870),
      (13, 0xfb73ea62d951c840, 0xfb73ea62d951c840)],
    #[
      (29, 0xcd456fe73ab29810, 0xa9ef56328bcd7410),
      (30, 0xe46cdf571b93a820, 0xafbc63528d9e4170),
      (30, 0x46cedf57b931a820, 0xacbd73628e9f5140),
      (30, 0xcd456fe73ab29810, 0xa9ef56328bcd7410),
      (11, 0xfc7e98ba56d43210, 0xfc5e98bad6743210),
      (12, 0xfc7e98ba56d43210, 0xfc5e98bad6743210),
      (13, 0xfc7e98ba56d43210, 0xfc5e98bad6743210),
      (12, 0x3cbed8fa96147250, 0x9cbed87a3614f250),
      (11, 0xcd4f98ba67e53210, 0xc5ef98ba674d3210),
      (13, 0xcd4f98ba67e53210, 0xc5ef98ba674d3210),
      (12, 0xcd4f98ba67e53210, 0xc5ef98ba674d3210),
      (12, 0x49cbd8fae3617250, 0x97bdc8ea351f6240),
      (11, 0x73fb62ead951c840, 0xd973c862fb51ea40),
      (12, 0x73fb62ead951c840, 0xd973c862fb51ea40),
      (12, 0xb73f62ea1d95c840, 0xc963f852eb41da70),
      (13, 0x73fb62ead951c840, 0xd973c862fb51ea40)]]

/-- Decode the quotient and kernel coordinates of an encoded binary extension. -/
def orderSixteenCoordinates (x : Fin 16) : Fin 8 × ZMod 2 :=
  (Fin.ofNat 8 x.val, ((x.val / 8 : ℕ) : ZMod 2))

/-- Encode the kernel coordinate in the high bit. -/
def orderSixteenCoordinateCode (x : Fin 8 × ZMod 2) : Fin 16 :=
  Fin.ofNat 16 (x.1.val + 8 * x.2.val)

/-- Binary extension coordinates and their four-bit codes are equivalent. -/
def orderSixteenCoordinateEquiv : Fin 8 × ZMod 2 ≃ Fin 16 where
  toFun := orderSixteenCoordinateCode
  invFun := orderSixteenCoordinates
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The product induced by the cocycle on the sixteen codes. -/
def orderSixteenExtensionMul (i : Fin 5) (code : ℕ) (a b : Fin 16) : Fin 16 :=
  let x := orderSixteenCoordinates a
  let y := orderSixteenCoordinates b
  orderSixteenCoordinateCode
    (parentMul i x.1 y.1, x.2 + y.2 + cocycleBit code x.1 y.1)

private def witnessAt (i : Fin 5) (a : Fin (cocycleCodes i).length)
    (b : Fin (characterCodes i).length) : Fin 42 × ℕ × ℕ :=
  ((witnessTable i)[a.val * (characterCodes i).length + b.val]?).getD (0, 0, 0)

private def witnessValid (i : Fin 5) (a : Fin (cocycleCodes i).length)
    (b : Fin (characterCodes i).length) : Prop :=
  let w := witnessAt i a b
  let c := (cocycleCodes i)[a]
  let χ := (characterCodes i)[b]
  let f (x : Fin 16) := orderSixteenLookup w.2.1 x.val
  let g (x : Fin 16) := orderSixteenLookup w.2.2 x.val
  (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    (∀ x y, f (orderSixteenExtensionMul i c x y) = orderSixteenRepMul w.1 (f x) (f y)) ∧
    (∀ x, orderSixteenRepCharacter w.1 (f x) = characterBit χ (orderSixteenCoordinates x).1)

private instance (i : Fin 5) (a : Fin (cocycleCodes i).length)
    (b : Fin (characterCodes i).length) : Decidable (witnessValid i a b) := by
  unfold witnessValid
  dsimp only
  infer_instance

section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem elementary_witness_0 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨0, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_1 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨1, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_2 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨2, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_3 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨3, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_4 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨4, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_5 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨5, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_6 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨6, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_7 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨7, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_8 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨8, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_9 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨9, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_10 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨10, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_11 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨11, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_12 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨12, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_13 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨13, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_14 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨14, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_15 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨15, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_16 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨16, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_17 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨17, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_18 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨18, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_19 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨19, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_20 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨20, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_21 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨21, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_22 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨22, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_23 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨23, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_24 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨24, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_25 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨25, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_26 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨26, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_27 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨27, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_28 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨28, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_29 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨29, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_30 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨30, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_31 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨31, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_32 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨32, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_33 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨33, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_34 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨34, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_35 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨35, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_36 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨36, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_37 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨37, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_38 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨38, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_39 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨39, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_40 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨40, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_41 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨41, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_42 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨42, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_43 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨43, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_44 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨44, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_45 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨45, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_46 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨46, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_47 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨47, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_48 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨48, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_49 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨49, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_50 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨50, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_51 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨51, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_52 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨52, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_53 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨53, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_54 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨54, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_55 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨55, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_56 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨56, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_57 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨57, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_58 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨58, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_59 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨59, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_60 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨60, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_61 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨61, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_62 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨62, by decide +kernel⟩ b := by
  decide +kernel

private theorem elementary_witness_63 : ∀ b : Fin (characterCodes 2).length,
    witnessValid 2 ⟨63, by decide +kernel⟩ b := by
  decide +kernel

private theorem witness_checked (i : Fin 5) :
    ∀ (a : Fin (cocycleCodes i).length) (b : Fin (characterCodes i).length),
      witnessValid i a b := by
  fin_cases i
  · decide +kernel
  · decide +kernel
  · intro a
    change Fin 64 at a
    fin_cases a
    · exact elementary_witness_0
    · exact elementary_witness_1
    · exact elementary_witness_2
    · exact elementary_witness_3
    · exact elementary_witness_4
    · exact elementary_witness_5
    · exact elementary_witness_6
    · exact elementary_witness_7
    · exact elementary_witness_8
    · exact elementary_witness_9
    · exact elementary_witness_10
    · exact elementary_witness_11
    · exact elementary_witness_12
    · exact elementary_witness_13
    · exact elementary_witness_14
    · exact elementary_witness_15
    · exact elementary_witness_16
    · exact elementary_witness_17
    · exact elementary_witness_18
    · exact elementary_witness_19
    · exact elementary_witness_20
    · exact elementary_witness_21
    · exact elementary_witness_22
    · exact elementary_witness_23
    · exact elementary_witness_24
    · exact elementary_witness_25
    · exact elementary_witness_26
    · exact elementary_witness_27
    · exact elementary_witness_28
    · exact elementary_witness_29
    · exact elementary_witness_30
    · exact elementary_witness_31
    · exact elementary_witness_32
    · exact elementary_witness_33
    · exact elementary_witness_34
    · exact elementary_witness_35
    · exact elementary_witness_36
    · exact elementary_witness_37
    · exact elementary_witness_38
    · exact elementary_witness_39
    · exact elementary_witness_40
    · exact elementary_witness_41
    · exact elementary_witness_42
    · exact elementary_witness_43
    · exact elementary_witness_44
    · exact elementary_witness_45
    · exact elementary_witness_46
    · exact elementary_witness_47
    · exact elementary_witness_48
    · exact elementary_witness_49
    · exact elementary_witness_50
    · exact elementary_witness_51
    · exact elementary_witness_52
    · exact elementary_witness_53
    · exact elementary_witness_54
    · exact elementary_witness_55
    · exact elementary_witness_56
    · exact elementary_witness_57
    · exact elementary_witness_58
    · exact elementary_witness_59
    · exact elementary_witness_60
    · exact elementary_witness_61
    · exact elementary_witness_62
    · exact elementary_witness_63
  · decide +kernel
  · decide +kernel

end

/-- Every listed cocycle and listed character has a representative with a verified
multiplicative and mark-preserving equivalence of the encoded carriers. -/
theorem order_sixteen_witness (i : Fin 5) {c χ : ℕ}
    (hc : c ∈ cocycleCodes i) (hχ : χ ∈ characterCodes i) :
    ∃ j : Fin 42, ∃ e : Fin 16 ≃ Fin 16,
      (∀ x y, e (orderSixteenExtensionMul i c x y) = orderSixteenRepMul j (e x) (e y)) ∧
        ∀ x, orderSixteenRepCharacter j (e x) =
          characterBit χ (orderSixteenCoordinates x).1 := by
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hχ
  let a' : Fin (cocycleCodes i).length := ⟨a, ha⟩
  let b' : Fin (characterCodes i).length := ⟨b, hb⟩
  let w := witnessAt i a' b'
  have h := witness_checked i a' b'
  refine ⟨w.1, {
    toFun := fun x => orderSixteenLookup w.2.1 x.val
    invFun := fun x => orderSixteenLookup w.2.2 x.val
    left_inv := h.1
    right_inv := h.2.1 }, h.2.2⟩

end Erdos1160
