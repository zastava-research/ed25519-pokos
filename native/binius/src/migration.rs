//! Testnet-independent benchmark message. A chain adapter supplies these fields from its state.
//! All variable-size destination material is length-prefixed. Hashing is done by prove_sig.
pub struct Intent<'a> {
    pub genesis: [u8; 32],
    pub program: [u8; 32],
    pub old_key: [u8; 32],
    pub nonce: u64,
    pub expires_at_slot: u64,
    pub suite: u16,
    pub new_key: &'a [u8],
}

impl Intent<'_> {
    pub fn encode(&self, relation: &[u8]) -> anyhow::Result<Vec<u8>> {
        let relation_len = u16::try_from(relation.len())?;
        let key_len = u32::try_from(self.new_key.len())?;
        let mut out = b"Zastava/Ed25519-PoKoS/migrate/v1\0".to_vec();
        out.extend(relation_len.to_le_bytes());
        out.extend(relation);
        out.extend(self.genesis);
        out.extend(self.program);
        out.extend(self.old_key);
        out.extend(self.nonce.to_le_bytes());
        out.extend(self.expires_at_slot.to_le_bytes());
        out.extend(self.suite.to_le_bytes());
        out.extend(key_len.to_le_bytes());
        out.extend(self.new_key);
        Ok(out)
    }
}
